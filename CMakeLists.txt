cmake_minimum_required(VERSION 3.27)
project(PatternGenPro)
set(CMAKE_CXX_STANDARD 17)

include($ENV{IDASDK}/src/cmake/bootstrap.cmake)
find_package(idasdk REQUIRED)

ida_add_plugin(PatternGenPro SOURCES main.cpp)
