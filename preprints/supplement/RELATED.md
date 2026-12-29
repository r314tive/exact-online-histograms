# Where the question sits

This is a guide to nearby results, checked on 29 December 2026.
It is intended to make a priority objection easy to formulate. The
bibliographies in the two papers give fuller publication details.

## The same distribution can serve a different objective

* [Vitter, 1985](https://ittc.ku.edu/~jsv/Papers/Vit85.Reservoir.pdf)
  describes Waterman's Algorithm R and ways to skip ahead. Admissions
  give the comparison policy. The present cost counts revelations of
  unknown letters, even when choosing the next read takes free computation.
* [Dai, Hu and Yi, journal version, Theorem 3.3](https://cs.uwaterloo.ca/~xiaohu/papers/tods-reservoir.pdf)
  give an instance bound for maintaining a sample of real items in a
  stream that may contain dummies. A particular real item must have
  its prescribed admission probability. In the two-letter example
  after AB, different pairs of positions yield the same histogram,
  so this argument does not force a read with probability 2/3.
* [Liu, Wang and Xia, Algorithm 2](https://arxiv.org/pdf/2107.01559)
  give the same sampling-histogram law at a fixed sample size.
  Their question concerns privacy. Here each incoming symbol expires
  before the policy learns whether the word ends there.
* [Gibbons and Matias, 1998](https://doi.org/10.1145/276305.276334)
  exploit repeated values with concise samples. [Duffield et al., 2017](https://arxiv.org/abs/1703.02693)
  study single-pass aggregation on repeated keys. [Ting, 2021](https://arxiv.org/abs/2104.05091)
  studies the cost of drawing positions without replacement from a
  given finite range. What matters here is which values at those
  positions must actually be revealed.

## A local optimum is a common mass

* [Makur and Singh, Theorems 2 and 5](https://arxiv.org/abs/2309.08475)
  treat the Doeblin coefficient, erasure and coupling. The minimum
  over possible next letters in the two papers uses this established
  construction. Applied again after removing the revealed letter,
  it gives the local preparation benchmark.
* [Ben-David et al., Theorem 11 and Lemma 12](https://arxiv.org/abs/2208.12896)
  use total variation to control queries to a hidden bit. We have
  a sequence of expiring letters and constraints at every prefix.
* [Angel and Spinka](https://arxiv.org/abs/1903.00632) and
  [Polyanskiy and Wu, Remark 10](https://arxiv.org/pdf/1508.06025v4)
  illustrate limitations on simultaneous couplings. Here private
  observations determine which inputs must share decisions. No
  joint distribution of the answers at different stops is prescribed.
* [Ben Daniel, 2026 preprint](https://arxiv.org/abs/2612.12703)
  studies causal matching of two randomized computations. The
  distinction between a distribution and when its output is determined
  is relevant to the second paper. The matching cost and the allowed
  couplings in that work differ from the cost of acquiring a letter.

## Linear and probabilistic state counts

* The prefix–suffix rank argument belongs to the theory of weighted
  automata. See [Carlyle and Paz, 1971](https://doi.org/10.1016/S0022-0000(71)80005-3)
  and [Ayache, Eyraud and Goudian, 2019](https://proceedings.mlr.press/v93/ayache19a.html).
  An arbitrary signed factorization can use negative coordinates.
  Our transition probabilities must be nonnegative and all letters
  must share a skip branch at each state.
* [Zhao, version 4, October 2026](https://arxiv.org/abs/2609.19707v4)
  separates local and shared realizations for partial trace data,
  with a common family of transition matrices. Our target consists of
  all word laws for a specified sampling problem. Time is public,
  and allowable transitions may differ by time.

## How to challenge the contribution

The focused search covered reservoir admission and skipping, concise
samples, exact sampling histograms, erasure and multiway coupling,
randomized queries, causal distance, realization and state complexity.
It included arXiv full-text searches and the papers linked above.
It cannot rule out equivalent formulations in other literatures or
unindexed work. It establishes no universal priority claim.

A particularly relevant predecessor would have all of the following
features or a reduction preserving them.

1. For each fixed input word and stop, the answer has exactly the
   uniform-subset histogram law. Sample identities may be forgotten.
2. Each read is chosen once. The decision and loss of access precede
   the end signal, and future actions can depend only on observations.
3. The objective involves one policy's cumulative excess above the
   full-past pointwise minima, or the number of private states needed
   to realize those minima with a public clock.

A result on computing a pending old histogram before a read, under the
same exactness constraint, would be especially useful for comparison
with the threshold at K=6. A prior proof covering any subset of these
conditions would also help clarify which assumption makes the difference.

