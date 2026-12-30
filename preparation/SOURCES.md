# Prior work and data sources

The following publications predate these drafts. The file names refer to the associated supplements.

* [Preprints A–B, version 1.0](https://doi.org/10.5281/zenodo.25738437). Paper B gives the sampling protocol used in the completion argument. The exact reference tables for three, four and five symbols were regenerated using `preprints/supplement/clock/export.py` at each alphabet size. They are `reference3.json`, `reference4.json` and `reference281.json` in `exact/data`.
* [Preprints C–F, version 1.0](https://doi.org/10.5281/zenodo.25758249). Paper D gives the state lower bound, the 179-state machine and two 181-state witnesses. Five JSON tables in `exact/data` are byte copies of `machine179`, `small3`, `small4`, `single181` and `weighted181` from `preprints/read-costs/state-limit/clock`. The same directory supplies `exact/reference/challenge.py` and `backward.py`. The challenge program also occurs in the supplement to B.

[Input checks](logs/input-source1.log) record byte comparisons. The [179-state machine](exact/data/machine179.json) answers the original 281-state challenge. Its width is an upper bound.

## New or local inputs

`local186` and `candidate181` are separate construction experiments. The local `exact/model.py` is an independent forward checker. `SOURCES.sha256` and `GENERATOR.sha256` in `exact` pin the input files and the earlier generator. The extensions, affine data, dual multipliers, compressed machines and numerical tests supplied here belong to the local review. No external solver is assumed correct. Numerical discovery used HiGHS 1.16.1 on one thread. The tests reconstruct the constraints and check rational identities or the full machine laws. They do not attempt to reproduce the solver's search path.

The paper gives specific references for related methods and the prior preprints. It makes no claim to a complete novelty search. AI assistance was used for development and adversarial checking. The review notes describe computational cross-checks, with no external peer review implied.

## Rights

Copyright © 2026 The authors. The author's software is under [MIT](exact/reference/D-MIT.txt). Text, original data and typesetting source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original license notices for the earlier materials are preserved in `exact/reference` with `AB-` and `D-` filename prefixes. References in those notices to `MIT.txt` refer to the corresponding prefixed license copy. Third-party works and tools retain their own terms.
