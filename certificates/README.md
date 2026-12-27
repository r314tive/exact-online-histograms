# Witness format

Each tar.zst file holds Lean source under a single `kernel/<tag>` directory and one text file named `order`. The five digits are the sorted multiplicities of the first five observations. The suffix length is nine. The first letter of each tag identifies a verification path.

| Tag | Partial rows | Representatives | Edges | Verification path |
| --- | ---: | ---: | ---: | --- |
| Z50000_9 | 13,566 | 511 | 810 | Ordered flows |
| Y41000_9 | 13,566 | 1,529 | 2,065 | Ordered flows and packed permutations |
| W32000_9 | 45,696 | 4,051 | 4,715 | Per-edge positional or dictionary checks |
| W31100_9 | 45,696 | 5,658 | 6,300 | Per-edge positional or dictionary checks |
| T22100_9 | 50,911 | 6,710 | 11,560 | Per-edge checks and offset-based link comparison |
| T21110_9 | 50,911 | 4,814 | 8,530 | Per-edge checks and offset-based link comparison |
| T11111_9 | 50,911 | 374 | 765 | Per-edge checks and offset-based link comparison |

The data constructors are in [Sparse/Data.lean](../Sparse/Data.lean) and [extras/Storage.lean](../extras/Storage.lean). They elaborate proposed tables. Correctness is checked on the resulting terms. A proposed orientation, dictionary or block decomposition supplies no logical assumption.

The archives contain 2,111 Lean modules in total. The modules named Data and Part hold the tables. Action and Swap verify the symmetry generators. Group selects the frame on each edge. The hP and hX modules prove local checks over explicit intervals. Each Result exports a suffix witness named `win`.

To inspect one case without writing any files, run the following from the repository root.

```bash
zstd -qdc certificates/T22100_9.tar.zst | tar -xOf - kernel/T22100_9/Result.lean
```

The [compressed manifest](SHA256SUMS) is relative to this directory. The [expanded manifest](expanded.sha256) is relative to the extraction root. The full build checks both.
