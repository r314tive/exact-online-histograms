# Preparing the final answer in exact online sampling

**30 December 2026 · Seven research drafts**

**Start with [Common transitions](unrestricted/common/common.pdf).** A single transition table that serves every optimal profile needs at least 187 terminal states. At widths 187 through 189 it needs 21 states whose answer distributions can change. One extra state brings this number down to 20, the minimum at any width. The law of the stored state after each six-letter word is fixed throughout.

For a concrete sampler or a small example with a prescribed family, see the [worked examples](unrestricted/common/README.md). [Changing the terminal law](unrestricted/common/frontier.pdf) gives a separate exact curve when the individual branch outputs of a specified implementation must also be preserved.

## Reading order

1. [Preparing a read](manuscript/preparation.pdf) studies when part of an exact answer can be selected before seeing the final symbol. [First guide](PREPARATION.md)
2. [Terminal memory](unrestricted/width.pdf) gives lower bounds and explicit machines for the optimal mean loss with a fixed experiment after six symbols. [Second guide](unrestricted/README.md)
3. [Switching costs](unrestricted/addenda/switching.pdf) asks which rows of one table must change to handle several optimal profiles. [Third guide and examples](unrestricted/addenda/README.md)
4. [How many output laws must change?](unrestricted/variation/responses.pdf) determines the price of changing terminal responses for any family of profiles under a common transition table. [Fourth guide and examples](unrestricted/variation/README.md)
5. [Exact terminal memory](unrestricted/terminal-exact/terminal.pdf) closes the width gap for each profile and determines a separate fixed-transition price for prescribed branch responses. [Fifth guide and examples](unrestricted/terminal-exact/README.md)
6. [Changing the terminal law](unrestricted/common/frontier.pdf) treats arbitrary families, characterizes the region close to the vertices and determines the full price curve for one specification of branch outputs.
7. [Common transitions](unrestricted/common/common.pdf) proves the width and price bounds with free branch outputs. It also compares sensitivity and price when only one parameter varies.

## Two memory questions

The alphabet and sample have size five. On each word and at every stop through eight, the sampler must return the histogram of a uniform sample of positions and minimize the probability of reading the new symbol. [The original machine](exact/data/machine179.json) does this with at most 179 states. The absolute minimum for that task stays open.

There is an additional objective. How often can the sampler settle the old part of its last read before it sees the new symbol? Prescribe the whole state distribution after each six-letter word. At width 179 the best mean preparation deficit is strictly greater than $48/15625$, and at most $554/171875$. Every optimal profile at the lower endpoint has a construction with 185 or 186 states. All preserve the prescribed six-letter law. They can change the reply made at a seventh-letter stop.

For an individual profile the transition table may depend on the profile. For a family it must be shared. Preserving the output law on each branch is an additional condition. In particular, the width floor of 190 in paper six applies to its prescribed laws. Paper seven allows each realization to choose the branch outputs freely.

## Replay

Extract into an empty directory. From the directory containing this guide, use CPython 3.11 or newer with assertions and the standard library. The Python checks need no network access, solver, external database or build. Keep all logs and new outputs outside the extracted tree.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS unrestricted/common/run.py --quick
```

The two new papers share one full suite. It works independently of the earlier suites.

```sh
set -eu
python3 -IBS unrestricted/common/run.py --all
```

To replay the five earlier suites too, run the following.

```sh
set -eu
python3 -IBS run.py
python3 -IBS unrestricted/run.py --all
python3 -IBS unrestricted/addenda/run.py --all
python3 -IBS unrestricted/variation/run.py --all
python3 -IBS unrestricted/terminal-exact/run.py --extended
```

The individual guides describe the scope of each replay and the separate Lean checks. Numerical identities, explicit machines and selected lemmas have executable checks. The analytic proofs require mathematical review.

## Provenance

The [source register](SOURCES.md) identifies the earlier preprints archived on Zenodo in [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). None of the seven local drafts has a DOI.

The earlier manuscript collection is included in this edition. [WIDTH.md](WIDTH.md)
