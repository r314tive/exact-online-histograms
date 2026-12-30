# Optimal preparation in exact online sampling

**30 December 2026 · Five research drafts**

**Start with [the exact width](unrestricted/terminal-exact/terminal.pdf)** for the new result, or with the [examples](unrestricted/terminal-exact/README.md) to generate a minimum-width machine. With a fixed state law at six symbols, the minimum width for optimal average preparation is 185 at ten exceptional first parameters and 186 elsewhere. Requiring no increase on any word relative to the reference machine gives exactly 186. The fifth paper sharpens the second. Both are preserved here.

1. [Preparing a read](manuscript/preparation.pdf) studies when part of an exact answer can be selected before seeing the final symbol. [First guide](PREPARATION.md)
2. [Terminal memory](unrestricted/width.pdf) gives lower bounds and explicit machines for the optimal mean loss with a fixed experiment after six symbols. [Second guide](unrestricted/README.md)
3. [Switching costs](unrestricted/addenda/switching.pdf) asks which rows of one table must change to handle several optimal profiles. [Third guide and examples](unrestricted/addenda/README.md)
4. [How many output laws must change?](unrestricted/variation/responses.pdf) determines the price of changing terminal responses for any family of profiles under a common transition table. [Fourth guide and examples](unrestricted/variation/README.md)
5. [Exact terminal memory](unrestricted/terminal-exact/terminal.pdf) closes the width gap for each profile and determines a separate fixed-transition price for prescribed branch responses. [Fifth guide and examples](unrestricted/terminal-exact/README.md)

## Two memory questions

The alphabet and sample have size five. On each word and at every stop through eight, the sampler must return the histogram of a uniform sample of positions and minimize the probability of reading the new symbol. [The original machine](exact/data/machine179.json) does this with at most 179 states. The absolute minimum for that task stays open.

There is an additional objective. How often can the sampler settle the old part of its last read before it sees the new symbol? Prescribe the whole state distribution after each six-letter word. At width 179 the best mean preparation deficit is strictly greater than $48/15625$, and at most $554/171875$. Every optimal profile at the lower endpoint has a construction with 185 or 186 states. All preserve the prescribed six-letter law. They can change the reply made at a seventh-letter stop.

For a fixed profile one can choose its own machine. A simultaneous realization has to share particular rows across profiles. Papers three and four count changes under different rules. The last theorem of paper five prescribes the individual branch outputs of one family. Its lower bound of 187 for the whole family uses that extra requirement.

## Replay

Extract the ZIP into an empty directory. Run these commands from the directory containing this guide. Keep logs and generated files outside the extracted tree. The verification uses CPython 3.11 or newer with assertions, the standard library and the included data. It requires no network access or numerical solver.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS unrestricted/terminal-exact/run.py --extended
```

The fifth suite works independently. Use the following commands for all five suites in order.

```sh
set -eu
python3 -IBS run.py
python3 -IBS unrestricted/run.py --all
python3 -IBS unrestricted/addenda/run.py --all
python3 -IBS unrestricted/variation/run.py --all
python3 -IBS unrestricted/terminal-exact/run.py --extended
```

All five entry points accept `--quick`. The individual guides also describe selected proofs in Lean 4.19.0, with their hypotheses and external checks.

## Provenance

The [source register](SOURCES.md) identifies the earlier preprints archived on Zenodo in [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). None of the five local drafts has a DOI.

The earlier manuscript collection is included in this edition. [RESPONSES.md](RESPONSES.md)
