#!/bin/bash
# Compile the two optional arithmetic programs into a new output directory.
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: bash bits/build-native.sh NEW-DIRECTORY" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")" && pwd -P)
out=$1
compiler=${CXX:-c++}
pkg-config --exists gmpxx
inc=$(pkg-config --variable=includedir gmpxx)
lib=$(pkg-config --variable=libdir gmpxx)
test -d "$inc"
test -d "$lib"
mkdir "$out"
"$compiler" -std=c++17 -O3 -Wall -Wextra -Werror "$root/enclose.cpp" -o "$out/enclose"
"$compiler" -std=c++17 -O3 -Wall -Wextra -Werror -I"$inc" "$root/cells.cpp" -L"$lib" -lgmpxx -lgmp -o "$out/cells"
"$out/cells" version
