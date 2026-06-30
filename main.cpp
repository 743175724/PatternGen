#include <ida.hpp>
#include <idp.hpp>
#include <loader.hpp>
#include <ua.hpp>
#include <bytes.hpp>
#include <segment.hpp>
#include <funcs.hpp>
#include <kernwin.hpp>
#include <nalt.hpp>
#include <lines.hpp>
#include <algorithm>
#include <cctype>
#include <string>
#include <vector>

struct sig_t
{
  qvector<uchar> bytes;
  std::vector<bool> fixed;
};

static std::string lower_copy(const char *s)
{
  std::string r = s == nullptr ? "" : s;
  for ( char &c : r )
    c = char(std::tolower(uchar(c)));
  return r;
}

static bool is_stack_name(const char *s)
{
  const std::string v = lower_copy(s);
  return v == "esp" || v == "ebp" || v == "rsp" || v == "rbp";
}

static bool text_mentions_stack_base(const char *s)
{
  const std::string v = lower_copy(s);
  return v.find("esp") != std::string::npos
      || v.find("ebp") != std::string::npos
      || v.find("rsp") != std::string::npos
      || v.find("rbp") != std::string::npos;
}

static bool op_uses_stack_reg(const op_t &op)
{
  processor_t *ph = get_ph();
  if ( ph != nullptr && ph->reg_names != nullptr && op.reg < ph->regs_num )
    if ( is_stack_name(ph->reg_names[op.reg]) )
      return true;
  qstring rn;
  return get_reg_name(&rn, op.reg, 0) >= 0 && is_stack_name(rn.c_str());
}

static bool operand_text_uses_stack(ea_t ea, int n)
{
  qstring colored;
  if ( !print_operand(&colored, ea, n) )
    return false;
  qstring plain;
  if ( tag_remove(&plain, colored) >= 0 )
    return text_mentions_stack_base(plain.c_str());
  return text_mentions_stack_base(colored.c_str());
}

static bool is_stack_displ(const insn_t &insn, int n, const op_t &op)
{
  flags64_t f = get_flags(insn.ea);
  if ( (n == 0 && is_stkvar0(f)) || (n == 1 && is_stkvar1(f)) )
    return true;
  if ( is_stkvar(f, n) )
    return true;
  return op_uses_stack_reg(op) || operand_text_uses_stack(insn.ea, n);
}

static void wildcard_range(std::vector<bool> &fixed, size_t begin, size_t end)
{
  if ( begin >= fixed.size() )
    return;
  end = std::min(end, fixed.size());
  for ( size_t i = begin; i < end; ++i )
    fixed[i] = false;
}

static size_t next_offb(const insn_t &insn, int n, size_t len)
{
  size_t next = len;
  const int cur = insn.ops[n].offb;
  for ( int i = 0; i < UA_MAXOP; ++i )
  {
    if ( i == n || insn.ops[i].type == o_void )
      continue;
    int off = insn.ops[i].offb;
    if ( off > cur && size_t(off) < next )
      next = size_t(off);
  }
  return next;
}

static void wildcard_operand(std::vector<bool> &fixed, const insn_t &insn, int n, size_t len, bool to_end)
{
  const op_t &op = insn.ops[n];
  if ( op.offb <= 0 || size_t(op.offb) >= len )
  {
    if ( to_end && len > 1 )
      wildcard_range(fixed, 1, len);
    return;
  }
  size_t begin = size_t(op.offb);
  size_t end = to_end ? len : next_offb(insn, n, len);
  if ( end <= begin )
    end = len;
  wildcard_range(fixed, begin, end);
}

static bool append_instruction(sig_t &sig, ea_t ea, ea_t selection_end)
{
  insn_t insn;
  int decoded = decode_insn(&insn, ea);
  if ( decoded <= 0 )
    return false;
  size_t len = std::min<size_t>(size_t(decoded), size_t(selection_end - ea));
  std::vector<bool> fixed(len, true);
  for ( int i = 0; i < UA_MAXOP; ++i )
  {
    const op_t &op = insn.ops[i];
    if ( op.type == o_void )
      break;
    if ( op.type == o_near || op.type == o_far )
      wildcard_operand(fixed, insn, i, len, true);
    else if ( op.type == o_displ && !is_stack_displ(insn, i, op) )
      wildcard_operand(fixed, insn, i, len, false);
    else if ( op.type == o_imm || op.type == o_mem )
      wildcard_operand(fixed, insn, i, len, false);
  }
  for ( size_t i = 0; i < len; ++i )
  {
    sig.bytes.push_back(get_byte(ea + i));
    sig.fixed.push_back(fixed[i]);
  }
  return true;
}

static void build_strings(const sig_t &sig, qstring *raw, qstring *escaped, std::string *mask, qstring *extended)
{
  for ( size_t i = 0; i < sig.bytes.size(); ++i )
  {
    const char *sep = i == 0 ? "" : " ";
    if ( sig.fixed[i] )
    {
      raw->cat_sprnt("%s%02X", sep, int(sig.bytes[i]));
      extended->cat_sprnt("%s%02X", sep, int(sig.bytes[i]));
      escaped->cat_sprnt("\\x%02X", int(sig.bytes[i]));
      mask->push_back('x');
    }
    else
    {
      raw->cat_sprnt("%s??", sep);
      extended->cat_sprnt("%s?", sep);
      escaped->append("\\x00");
      mask->push_back('?');
    }
  }
}

static int count_text_matches(const qstring &pattern, ea_t anchor)
{
  segment_t *text = get_segm_by_name(".text");
  if ( text == nullptr )
    return -1;
  compiled_binpat_vec_t compiled;
  qstring err;
  if ( !parse_binpat_str(&compiled, anchor, pattern.c_str(), 16, PBSENC_DEF1BPU, &err) )
  {
    msg("[ERROR] parse_binpat_str failed: %s\n", err.c_str());
    return -2;
  }
  int count = 0;
  ea_t pos = text->start_ea;
  while ( pos < text->end_ea )
  {
    ea_t hit = bin_search(pos, text->end_ea, compiled, BIN_SEARCH_NOBREAK | BIN_SEARCH_NOSHOW);
    if ( hit == BADADDR )
      break;
    ++count;
    if ( hit + 1 <= pos )
      break;
    pos = hit + 1;
  }
  return count;
}

struct plugin_ctx_t : public plugmod_t
{
  virtual bool idaapi run(size_t) override
  {
    ea_t start = BADADDR, end = BADADDR;
    if ( !read_range_selection(get_current_viewer(), &start, &end) || start == BADADDR || end <= start )
    {
      msg("PatternGenPro: select a code range in disassembly first.\n");
      return true;
    }

    sig_t sig;
    for ( ea_t ea = start; ea < end; )
    {
      insn_t insn;
      int decoded = decode_insn(&insn, ea);
      if ( decoded <= 0 )
      {
        msg("PatternGenPro: decode_insn failed at %a\n", ea);
        return true;
      }
      if ( !append_instruction(sig, ea, end) )
        return true;
      ea += std::min<ea_t>(ea_t(decoded), end - ea);
    }

    qstring raw, escaped, extended;
    std::string mask;
    build_strings(sig, &raw, &escaped, &mask, &extended);

    ea_t cur = get_screen_ea();
    if ( cur == BADADDR )
      cur = start;
    qstring func;
    if ( get_func_name(&func, cur) <= 0 )
      func = "<no function>";
    ea_t offset = cur - get_imagebase();

    msg("==============================================================================\n");
    msg("Function: %s   Address: 0x%a   Offset: 0x%a\n", func.c_str(), cur, offset);
    msg("------------------------------------------------------------------------------\n");
    msg("Raw:       %s\n", raw.c_str());
    msg("Escaped:   \"%s\"\n", escaped.c_str());
    msg("Mask:      \"%s\"\n", mask.c_str());
    msg("Extended:  %s\n", extended.c_str());

    int matches = count_text_matches(extended, start);
    if ( matches == 1 )
      msg("[OK] Unique signature (1 match in .text)\n");
    else if ( matches > 1 )
      msg("[WARN] Signature matches %d locations - not unique!\n", matches);
    else if ( matches == 0 )
      msg("[ERROR] Self-search failed (bug in algorithm)\n");
    else if ( matches == -1 )
      msg("[ERROR] .text segment not found\n");
    msg("==============================================================================\n");
    return true;
  }
};

static plugmod_t *idaapi init()
{
  return new plugin_ctx_t;
}

plugin_t PLUGIN =
{
  IDP_INTERFACE_VERSION,
  PLUGIN_UNL | PLUGIN_MULTI,
  init,
  nullptr,
  nullptr,
  "PatternGenPro",
  "Generate byte patterns from selected code",
  "PatternGenPro",
  "Alt-Z",
};
