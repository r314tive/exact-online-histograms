# Exact online sampling and the representation of its witnesses

**30 December 2026**  
Drafts for review. These working papers have no separate DOI or external peer review.

## The question

A sampler decides whether to inspect a letter before it sees the letter or knows whether the stream stops there. At each possible stop the output histogram must have the law of a sample of positions drawn uniformly without replacement. This condition is imposed separately for every fixed input word. The internal randomness is averaged out first.

For a prefix w, the answers possible without seeing the next letter share a common subdistribution. Subtracting its largest possible mass from one gives a local lower bound on the read probability. The earlier theorem for five letters, sample size five and horizon 15 supplies **one** finite rational machine reaching every such bound simultaneously. G and H study the resulting costs. I asks how many bits of the numerical witness are determined by its balance equations.

| Text | Question | Scope |
|---|---|---|
| G · [Occupancy paths and read savings in exact online sampling](papers/occupancy-paths.pdf) | How much does word order matter? | Under the uniform iid law the average saving is 3035774897/47607421875 reads over 15 positions. The [interactive calculation](savings.html) compares words and laws. |
| H · [A single costly prefix in exact online sampling](papers/single-cost.pdf) | Can all excess cost be concentrated on one prefix? | For rational worst excess δ in [0, 13/200] the least uniform mean is δ/5¹⁴. Lean reaches a shorter interval. Extending it to 13/200 requires the argument in H and exact external arithmetic. The largest endpoint is open. |
| I · [How many bits determine a balanced row?](bits/conditional-codes.pdf) | How do fixed bit masks, arbitrary tags and conditional indices differ? | An optimal mask captures 99.8591% of the possible savings of independent, fixed-length row tags on the 305,661 free rows. The [mask example](bits/balances.html) also shows how a given sum changes the question. |

The weight and mask theorems use an explicit scalar model. Given fixed side data and row sums, the joint fixed-length index for **all** assignments of 319,590 rows needs 385,682,398 bits. Seven separately byte-aligned indices use 48,210,303 bytes in total. With structure and retained fields, the seven J9 files use 72,928,105 bytes. No claim is made about the shortest unrestricted certificate, the amount of online state or CPU performance. I proves general results in Lean and computes the instance sizes separately.

## Check the small copy

Use CPython 3.11 or later with the standard library, including `lzma`. Run from the extracted directory. The following commands need no network, solver, compiler or large witness.

```sh
python3 -IBS notes.py
python3 -IBS bits/brute.py
python3 -IBS bits/ranks.py
```

The first command checks the local hashes, recomputes the examples and the two laws over 8,035 distinct savings, checks the arithmetic logs and tests recorded counts. The other commands exhaust small mask and rank problems. These commands do not execute Lean. Each HTML example works offline, with a choice of English and Russian.

## Repeat the checks with the original witnesses

The small package avoids another copy of the large data. Use the original **private-weights-lean.zip** in [the C–F collection](https://doi.org/10.5281/zenodo.25758249). Place it unchanged at `EF/upload/private-weights-lean.zip`, creating the two directories as necessary. The full personal archive already has this file. It has 75,887,973 bytes, 214 members and SHA-256 `85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b`.

```sh
python3 -IBS notes.py --with-ef
python3 -IBS frontier/replay.py
python3 -IBS bits/independent50000.py
```

The first command checks saved Lean reports against the exact published input, checks the direct imports against the recorded Mathlib dependency list and runs negative controls on the reports. The second runs the eight arithmetic checks used in H. The third reconstructs the smallest J9 instance by an independent rank calculation. Use a POSIX host for the full computations. The saved runs used macOS 26.6.2 arm64 on an Apple M4 Pro with 48 GiB RAM.

For all seven J9 indices, use Bash, C++17 with 128-bit unsigned integers and 64-bit `unsigned long`, pkg-config, and GMP with its C++ interface. Choose fresh sibling directories for any output.

```sh
bash bits/build-native.sh ../code-tools
python3 -IBS bits/testcells.py --native ../code-tools/cells
python3 -IBS bits/cells.py --native ../code-tools/cells --zip EF/upload/private-weights-lean.zip --pack ../data-j9
python3 -IBS bits/evidence.py --data ../data-j9
python3 -IBS bits/independent50000.py --data ../data-j9
python3 -IBS bits/enclose.py --native ../code-tools/enclose
python3 -IBS bits/per_row.py --native ../code-tools/cells --bounds ../code-tools/enclose
```

The encoder regenerates J9 and decodes all seven cases back to their original bytes. The next two programs compare the seven file lengths and SHA-256 digests with the recorded values and independently reconstruct all 266,023 bytes of case 50000. The last two commands check the joint bit count by interval arithmetic and compare each row count with directed integer bounds or an exact fallback. The fixed-rate calculation is independent of J9 and can be repeated with `python3 -IBS bits/rates.py --sliding`.

The file `bits/PORTABLE.ru.md` is the template for a separate U8 recovery archive. Its restoration command requires the U8 data. This reading copy contains the program to make that archive, without the data. The [tail table notes](tails/README.ru.md) explain what Lean checks about the packed counts and what is verified separately.

## Lean 4.19.0 and Mathlib v4.19.0

Start in the extracted directory with Bash, Elan, Git, curl, tar, gzip, a C++17 compiler supporting unsigned 128-bit integers, POSIX getrusage and zlib development files. The dependency step may contact the network. The author used preinstalled dependencies. The recorded [full run](evidence/joint-complete1-receipt.log) took 19,154.73 seconds with JOBS=10. The [short run](evidence/joint-trial4-receipt.log) with relative library paths and only the required packages took 763.43 seconds with JOBS=4. Their largest recorded child process RSS values were 20.53 GB and 10.96 GB respectively. These observations do not measure simultaneous total memory. The example uses four jobs. The two paths beginning with `../ef-` must be new.

```sh
(
  set -eu
  kit="$PWD"
  python3 -IBS joint/run.py extract ../ef-environment
  cd ../ef-environment
  unset LEAN_PATH LEAN_SRC_PATH
  bash dependencies.sh
  lake env python3 -IBS "$kit/joint/closure.py" --live
  lake env python3 -IBS "$kit/bits/runlean.py"
  JOBS=4 lake env python3 -IBS "$kit/joint/launch.py" "$kit/../ef-joint-full" full
)
```

For a shorter trial, change `ef-joint-full` to `ef-joint-smoke` and the last argument to `smoke`. Only the full check joins all seven witnesses to [the common conclusion](joint/Joint.lean) and [the longer formal interval](joint/Wider.lean). The formal mean and tail identities concern nonnegative rational weights and rational thresholds. Probabilities require normalized weights. The broader arguments for real distributions, the full endpoint bounds in H and the concrete bit counts in I each use reasoning outside the kernel.

## Sources

Each paper sits next to its TeX source. The build scripts use Tectonic 0.17.0, a populated TeX cache and ReportLab 4.4.10. From the package root, run `python3 -IB papers/build.py ../typeset-GH` and `python3 -IB bits/code_build.py ../typeset-I`. These verify byte identity on the author's setup. Local TeX and font versions may affect output bytes.

The [bibliography](papers.bib) distinguishes the two earlier public collections from these drafts. See [rights and attribution](RIGHTS.md) and [MIT terms](MIT.txt). The manuscripts disclose the use of AI assistance. The earlier deposits do not include these three texts.

