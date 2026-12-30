# Exact terminal memory for optimal preparation in online sampling

**30 December 2026 · Research draft**

[Paper](terminal.pdf) · [LaTeX](terminal.tex) · [All five drafts](../../README.md) · [Original formulation](../../manuscript/preparation.pdf)

## Result

Sample five positions from an online stream over five symbols. Require the exact histogram law on each input and minimum read probability at each stop through eight. Time is free. Prescribe the complete distribution of retained states after *each* ordered six-symbol input to agree with [machine179](../../exact/data/machine179.json). The terminal layer is the memory retained after symbol seven on continuing. We maximize the uniform mean mass of final reads for which the old four symbols are settled before seeing the eighth. The optimal mean deficit is $48/15625$ and every optimum has maximum deficit $17/252$.

Each optimal loss profile is described by two probability vectors $p,q$ of length four. Their coordinates refer to symbols 1 through 4 in that order. Write $\eta=0$ at the four vertices and six edge midpoints of the first tetrahedron and $\eta=1$ elsewhere.

| Question | Answer |
|---|---|
| Minimum terminal width for one prescribed optimal profile | $185+\eta$, independent of $q$ |
| Minimum width if the loss must never increase on any word relative to machine179 | 186, with uniform $p$ and any $q$ |
| Minimum number of nonpure labels | $30+\eta$, attainable with 155 pure labels |
| Minimum pure count if the profile and nonpure count may be chosen | 148 |
| Minimum with the individual branch outputs of **one186** and common transitions | 185 if $p$ stays at a single vertex, otherwise 186 if $\lambda$ is constant, 187 if it varies |

Here $\lambda(p)=(2p_1+p_2+3p_3,p_1+4p_3)$. A label is pure if all its reads are prepared and it never skips with answer 01234. Independently minimizing the two counts loses seven labels in the joint bound. A stronger bound of $188+\eta$ applies if exactly 148 labels are used on the 854 selected branches. This condition fails in the sharp examples.

The construction permits different answers at a seventh-symbol stop while respecting the same read decision as on continuation. The theorem does not impose the reference stopping table on individual states. Changing the prescribed experiment after six symbols or changing the laws of individual branches in the last row of the table leads to different questions.

## Generate a machine

Start in the root of the extracted archive and keep all output outside it. Use CPython 3.11 or newer. The first command generates an optimal machine at an edge midpoint. The second selects uniform $p,q$. The third keeps every transition fixed in the prescribed family. Vectors are written as four comma-separated exact fractions of sum one. Diagnostics go to standard error. Each JSON is suitable for the two original verifiers.

```sh
set -eu
demo=$(mktemp -d ../width-example-XXXXXX)
u=1/4,1/4,1/4,1/4
python3 -IBS unrestricted/terminal-exact/witness.py --emit 0,1/2,0,1/2 "$u" >"$demo/midpoint.json"
python3 -IBS unrestricted/terminal-exact/witness.py --emit "$u" "$u" >"$demo/uniform.json"
python3 -IBS unrestricted/refute180/step186/emit.py --static --emit "$u" "$u" >"$demo/shared.json"
```

The [selector](witness.py) reorders the four nonzero symbols in both vectors and transports all 179 intermediate state signatures when needed. It checks the resulting machine by exact integer arithmetic before writing. There are 24 permutations and 576 products to verify.

## Replay the evidence

```sh
set -eu
python3 -IBS unrestricted/terminal-exact/run.py --inventory
python3 -IBS unrestricted/terminal-exact/run.py --extended
```

The [driver](run.py) has three levels. `--quick` checks a small set of finite identities, both pivot lists, the short counterexamples and five generated files. The default `--all` adds both lower-bound derivations, symbolic and integer verification, prescribed-law tests, and both reference verifiers. `--extended` also repeats the earlier independent calculations. Each level checks the complete manifest before and after the tests. Do not use Python's optimization flag. No package installation is needed for these steps.

| Claim | Reproducible evidence |
|---|---|
| Equations and rank bounds | [Two eliminations](../blind185/verify185.py) and [geometric checks](../tightlower/centres.py). The linear algebra on general realizations is in Sections 3 through 5. |
| Extra hypothesis for the stronger bound | [Contact and matching checks](../proof186/check.py) distinguish the number of shared edges from the number of answers. [Stress test](../tightlower/stress.py) checks the finite premises on 44 witnesses. |
| Existence for all real profiles | [Seven-coefficient verification](../blindterminal/symbolic.py) checks the full affine identities and the common minima. The [four families](../refute180/step186/check.py) come with rational tables and axes. |
| Direct evaluation | [Integer verifier](integers.py) checks each terminal label and all 70 old parts. [Original checks](published.py) make 109 calls on 98 distinct machines. |
| Rank 152 | [Pivot order](../readwe02/triangular.csv), [peeling](../readwe02/peel.py), [support export and comparison](triangle.py) and [Lean proof](lean/Staircase.lean). The four rounds contain 94, 28, 28 and 2 new labels. |
| Fixed transitions | [Recoding](../readwe02/recode.py), [explicit rational coefficients](../readwe02/recoding.json) and [independent derivation](../refute180/step186/prescribed.py). |

Two failure cases in [41 negative controls](controls.py) are short enough to check by hand. After 002234 the state numbered 88 has probability $1/6$. Substituting the old seventh reply in **one186** would use skip probabilities $2/7$ and zero at the same state. At $p=e_1,q=e_4$ on 00023400, keeping the changing transition of **one186** at its central value gives joint mass $71/672$ for a final read with output 00023 instead of $3/28$.

## Optional Lean checks and typesetting

Use Bash and Lean 4.19.0 with absolute paths on `LEAN_PATH` to Mathlib v4.19.0 and its compiled dependencies. The [driver](lean/verify.sh) checks 50 named declarations and rejects ten deliberately false variants. [Rows](lean/Rows.lean) treats row independence, factorization and a one-dimensional obstruction over a field. [Staircase](lean/Staircase.lean) checks two concrete support lists in the kernel and transfers independence to competing factorizations. [Counts](lean/Counts.lean) and [Geometry](lean/Geometry.lean) treat the numerical consequences of the stated hypotheses and individual algebraic steps. The external exporter ties the lists to the JSON and CSV. The reduction of the sampler, all geometric cases together and the correctness of the Python programs are outside the formal proof.

Tectonic 0.17.0 with its cached bundle reproduces the paper offline.

```sh
set -eu
bash unrestricted/terminal-exact/lean/verify.sh
pdfdir=$(mktemp -d ../width-typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/terminal-exact/terminal.tex
```
