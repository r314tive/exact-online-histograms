# Exact online histograms · research drafts

**30 December 2026** · [Продолжение работы по-русски](CONTINUE.ru.md) · [Open calculations](work/README.md) · [File checks](#check-the-snapshot)

This branch is a stand-alone snapshot. It contains 20 distinct draft manuscripts with source files, finite examples, checkers and selected Lean developments. Each PDF has a TeX source beside it. One companion appears twice so that the equations package can be read separately.

The earlier collections are available on Zenodo, [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). Those DOIs identify the earlier deposits. The new texts are working drafts. AI assistance was used in development and checking. Internal reviews and computational checks do not establish external peer review.

## Where to start

| Question | Manuscripts and material |
| --- | --- |
| How does the order of the input affect read savings? | [G · Occupancy paths](ghi/papers/occupancy-paths.pdf) · [H · A single costly prefix](ghi/papers/single-cost.pdf) · [G–I guide](ghi/GHI.md) |
| How many bits determine a row or a distance string? | [I · Balanced rows](ghi/bits/conditional-codes.pdf) · [K10 · Distance strings](k10/2026-12-30-K10/distance-words.pdf) · [K10 guide](k10/README.md) |
| What can a sampler prepare before it reads the last letter? | [Preparation](preparation/manuscript/preparation.pdf) · [179-state example](preparation/constrained/swap179.json) · [Arithmetic review](preparation/REVIEW.md) |
| How much memory is needed for optimal preparation? | [First bounds](preparation/unrestricted/width.pdf) · [Exact width](preparation/unrestricted/terminal-exact/terminal.pdf) |
| Which transition or response rows must change? | [Switching](preparation/unrestricted/addenda/switching.pdf) · [Output laws](preparation/unrestricted/variation/responses.pdf) · [Common transitions](preparation/unrestricted/common/common.pdf) · [Terminal law](preparation/unrestricted/common/frontier.pdf) |
| What is the effect of editing a table or displacing a state? | [Edits](preparation/unrestricted/shorter-q/edits.pdf) · [Two moving states](preparation/unrestricted/shorter-q/rank.pdf) · [Sensitivity](preparation/unrestricted/shorter-q/sensitivity.pdf) · [Threshold](preparation/unrestricted/shorter-q/endpoint.pdf) |
| What happens at widths 187–190? | [One more state](preparation/unrestricted/stop-seven/displaced.pdf) · [Last plateau](preparation/unrestricted/stop-seven/plateau.pdf) · [Minimum-price slices](preparation/unrestricted/stop-seven/joint.pdf) · [Joint dependence](preparation/unrestricted/stop-seven/spectrum.pdf) |
| How many bounded-degree equations define a set on a simplex? | [Paper](equations/equations.pdf) · [Examples and reproduction](equations/README.md) · [Exact scope of Lean](equations/LEAN.md) · [Open denominator problem](work/README.md) |

The [published 179-state solution](preparation/exact/data/machine179.json) establishes an upper bound for the original read problem. The preparation papers impose an additional objective and fix the distribution after six symbols. The resulting widths 185 and 186 depend on the terminal profile. These results leave the minimum for the original problem open.

## Check the snapshot

Use CPython 3.11 or later with assertions enabled. Start at the root of this branch. The following commands need only the standard library. They check the file inventories, stored results and a selection of exact calculations. The screen reader checks the saved search output and lists a representative.

```sh
python3 -IBS verify_snapshot.py
python3 -IBS preparation/run.py --inventory
python3 -IBS equations/inventory.py
python3 -IBS ghi/notes.py
python3 -IBS k10/supplement.py
python3 -IBS preparation/unrestricted/stop-seven/run.py --quick
python3 -IBS work/denominators/quadratic/read.py --mask 554703068
```

[Full preparation runs](preparation/README.md), [equations checks](equations/README.md), [G–I reproduction](ghi/GHI.md) and [K10 reconstruction](k10/README.md) have separate requirements. G–I and K10 are the small editions. Full certificate replay uses the original E/F data from the published collection. The optional K10 reconstruction creates eight data files. Run it in a separate copy to keep this snapshot intact.

The newest [working notes](work/README.md) include provisional arguments, numerical searches and an unfinished case. No Lean theorem about the minimum common denominator is claimed.

## Attribution and reuse

Original prose and data are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original software and proof scripts are under the [MIT license](equations/LICENSE-MIT.txt). See the [source register](preparation/SOURCES.md) and [component credits](equations/RIGHTS.md). Third-party works retain their own terms.
