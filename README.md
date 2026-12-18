# Busemann functions for directed distances in bipolar-oriented planar maps

This Lean 4 project presents the main results of [Jacopo Borga, Ewain Gwynne and Yuanzheng Wang, arXiv:2612.18914v1](https://arxiv.org/abs/2612.18914v1) for Palomar. It treats both longest and shortest directed paths. **This is a preparation copy.** Full verification and submission are pending.

Read the [statement module](BusemannEntry/Challenge.lean) beside the [proof module](BusemannEntry/Solution.lean). The [comparison configuration](comparator.json) selects 13 declarations in `BipolarBusemann.Palomar`. Each statement has a deliberate proof hole in the Challenge. Each corresponding Solution declaration invokes the development included here. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

## The map and its Busemann functions

The KMSW sewing procedure converts the forward increments of a two-sided random walk into an infinite bipolar-oriented half-plane map. The nonnegative face weights satisfy (1.3)–(1.5). Some off-diagonal weight is positive, both coordinate sums weighted by the respective index minus one are one, and the moment of order 2 + η is finite for some positive η. The same choice of distance is used throughout each theorem.

A Busemann function records how directed distances from two starting vertices differ when their common target escapes to infinity. [Definition 1.5](https://arxiv.org/pdf/2612.18914v1#page=7) tests every injective sequence of targets for which distances from each fixed start are eventually positive and finite. This qualification matters because longest path lengths can be unbounded. The function vanishes at index zero and the distance difference eventually equals the corresponding difference of function values. Existence includes at least one admissible sequence and uniqueness of the normalized function.

Write X for the process along the boundary vertices with an outgoing edge, indexed west to east by the integers. Write Y and Y₋₁ for the processes along the leftmost directed paths from boundary indices 0 and −1, respectively. The paths use nonnegative indices. A vertex lookup can fail in a general sewing state. The existence conclusions prove that the required vertices are present almost surely.

## The thirteen statements

The links point to [Theorem 1.6](https://arxiv.org/pdf/2612.18914v1#page=7), [Theorem 1.7](https://arxiv.org/pdf/2612.18914v1#page=8) and [Proposition 1.8](https://arxiv.org/pdf/2612.18914v1#page=9). An increment at k means the value at k minus the value at k − 1. The statements about the laws apply to every measurable version satisfying the Busemann predicate almost surely.

| Declaration | Claim |
| --- | --- |
| `thm_1_6` | X exists uniquely almost surely and has a measurable version. |
| `thm_1_7_i` | All boundary increments are independent. |
| `thm_1_7_ii` | The increments have a common law for k ≥ 1 and a common law for k ≤ 0. The two laws may differ. |
| `thm_1_7_iii` | Almost surely each boundary increment at k ≥ 1 is at most −1 for longest paths and at least −1 for shortest paths. |
| `thm_1_7_iv` | The law of X(1) has nonsingleton support. |
| `prop_1_8_exists_y` | Y exists uniquely almost surely and has a measurable version. |
| `prop_1_8_i` | The increments of Y are independent. |
| `prop_1_8_ii` | The increments of Y have the same distribution at all positive indices. |
| `prop_1_8_iii` | The same almost sure increment bounds hold for Y at every positive index. |
| `prop_1_8_iv` | The law of Y(1) has nonsingleton support. |
| `prop_1_8_v` | Y is independent of X restricted to nonnegative indices. |
| `prop_1_8_exists_z` | Y₋₁ exists uniquely almost surely and has a measurable version. |
| `prop_1_8_law_z` | Y₋₁ and Y have the same law as entire processes. |

## Errata and deviations

The [comparison with arXiv v1](docs/ERRATA-AND-DEVIATIONS.md) records one local proof typo and five groups of deviations for this scope. None changes the conclusions. The earlier proofs use eventual reachability. The [arXiv bridge](BipolarBusemann/ArxivV1.lean) proves that, given the established existence result, the two predicates agree for every candidate on a common event of probability one. Measurable versions therefore transfer along with uniqueness, laws and independence.

## Build and comparison

Use a fresh checkout, Git, elan, the committed toolchain and the dependency revisions in [lake-manifest.json](lake-manifest.json). On Linux with working bubblewrap and unprivileged user namespaces, run the following from the project root. The Solution build is substantial.

```sh
lake exe cache get
lake build BusemannEntry.Challenge BusemannEntry.Solution
lake comparator --config comparator.json
```

The build expects exactly 13 deliberate Challenge holes. The Solution must pass without any. The local comparison is a preflight. Palomar separately authenticates dependencies, protects the Challenge, checks the proof export with independent kernels and reviews the statement descriptions. See the [submission guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

## Authors, scope and license

Jacopo Borga, Ewain Gwynne and Yuanzheng Wang are the formalization authors and responsible maintainers. The earlier [Lean development](https://github.com/ewaingwynne/bipolar-busemann/tree/361c872b310e04b83e96ad1912e39993c416d0d3) supplies the proofs. This extraction contains the dependencies of the 13 selected results. Other results from the paper are outside the comparison. The earlier triangulation work supplies general directed-distance infrastructure.

Claude Sonnet and Fable contributed to the original proofs, with separate agent statement audits. OpenAI Codex contributed the arXiv correspondence, prepared this interface and ran targeted checks. No independent human certification or novelty claim is made. The [metadata](formalization.yaml) records scope, sources, automation and review.

The project uses the [MIT license](LICENSE). See [attribution and third-party terms](ATTRIBUTION.md), including the Apache 2.0 notices for DLQG1.
