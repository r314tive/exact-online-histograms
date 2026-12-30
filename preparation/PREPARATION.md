# Preparing a read in exact online sampling

**30 December 2026 · Review draft**

Read the [paper](manuscript/preparation.pdf) or its [LaTeX source](manuscript/preparation.tex). See the [proof and review map](REVIEW.md) for what each check establishes and [input provenance](SOURCES.md) for the published material.

With $K\ge3$ symbols and $K$ draws, we require exact sample histograms and minimum read probability for every input and stop through $K+3$. A prepared read commits to the old part of the answer before inspecting the incoming symbol. The paper derives the best online preparation at each past. A single policy attains all those individual values precisely for $K\ge4$. For $K=3$ the six-coordinate minimal set for each initial permutation consists of three triangles. For $K=4,5$ we give the price of a rank constraint on the order information visible in final losses.

For $K=5$, retain the entire private-state distribution of D’s 179-state machine at every six-letter past. With subsequent memory free the smallest worst loss is $17/252$ and the smallest uniform mean is $48/15625$. The optimal profiles form a product of two probability simplices. There is an affine choice of machines of width at most 197. A second construction fixes all transitions and uses 201 labels. When its individual branch laws at every parameter must also be preserved, the exact number for this whole family is $197+\max(0,4-r)$, with $r$ the number of transition rows allowed to vary. Without this last requirement the minimum terminal width at the optimal mean remains open. In particular, we do not know whether 179 suffice. The unrestricted minimum width for optimal reads alone is still between 162 and 179.

## Replay offline

Use CPython 3.11 or newer with assertions enabled. No network, solver, Python package installation or database is required for the numerical checks. Unpack a fresh archive, then run from the directory containing `run.py`. Keep output files outside that directory. The inventory rejects extra files, links and byte changes.

```sh
python3 -IBS run.py --inventory
python3 -IBS run.py --quick
python3 -IBS run.py
```

The last command runs the complete numerical suite. It enumerates all 142 rank-optimal profiles, checks 110 shorter alternatives, verifies the dual bounds and tests all 16 vertices of each affine family. The quick mode samples the two enumerations and omits the final block of independent checks. Run `python3 -IBS run.py --audit` for that block alone. The tests use exact integers and fractions. The commands return nonzero on failure. Runtime depends on hardware. The complete run takes several minutes on the test Mac.

## Generate a machine

The profile parameters are two vectors of four nonnegative fractions summing to one, indexed by symbols 1 through 4. With uniform first vector, every choice of second vector avoids increasing the loss of D on any input. The first example selects a boundary point. The second keeps all transition probabilities fixed across the family. The third fixes two of four skip rows. The fourth generates one of the rank-optimal examples from Section 7.

```sh
set -eu
out=$(mktemp -d ../generated-XXXXXX)
python3 -IBS constrained/section.py --emit 1/4,1/4,1/4,1/4 1/3,0,2/3,0 > "$out/width197.json"
python3 -IBS constrained/section.py --width 201 --emit 1,0,0,0 0,1,0,0 > "$out/width201.json"
python3 -IBS constrained/routing.py --mask 5 --emit 1,0,0,0 0,1,0,0 > "$out/width199.json"
python3 -IBS exact/all_five.py 31 04 12 > "$out/rank3.json"
for f in "$out"/*.json
do
  python3 -IBS exact/reference/challenge.py "$f"
done
```

The four-bit mask in `routing.py` freezes the skip transitions from states 21, 27, 34 and 45, in increasing bit order. Each set bit adds one terminal label. Bit $j$ in the separate five-bit mask of `all_five.py` selects the extra middle label for symbol $j$. Arguments after the mask name disjoint pairs of selected symbols. A pair uses its two distinct symbols in increasing order. The order rank is the population count of the mask minus the number of pairs. These examples allow a public clock, with labels counted separately within each layer.

## Lean and typesetting

For the optional formal checks use Lean 4.19.0 with the matching, already built Mathlib v4.19.0 and its dependencies. The six Lean files are independent. If the matching Lean executable is on `PATH` and absolute paths to the compiled Mathlib and dependency libraries are on `LEAN_PATH`, run

```sh
bash lean/verify.sh
```

The script also needs Bash, Python 3, `nice`, `shasum` and standard Unix utilities. It compiles each file with warnings as errors, checks the axiom reports and runs three deliberately false variants in a disposable directory. Their rejection is part of the test. The expected last line begins with `PASS expected rejection of scale 59`. The 79 checked statements include finite weak duality, the affine extension under stated hypotheses, the algebra of the comparison with D and the two exact ranks for the 12 by 25 matrix. The [review map](REVIEW.md) lists the manual steps.

With Tectonic 0.17.0 and the resources already cached, an optional offline build is

```sh
set -eu
out=$(mktemp -d ../typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$out" manuscript/preparation.tex
```

The PDF is included. This draft and its local certificates have no assigned DOI. The two Zenodo identifiers in the paper refer to the earlier preprints only.
