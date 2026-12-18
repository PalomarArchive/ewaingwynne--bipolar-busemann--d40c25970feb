# Errata and deviations

This record covers the 13 [Lean statements](../BusemannEntry/Challenge.lean) for Theorems 1.6 and 1.7 and Proposition 1.8, together with selected steps of their proofs. Page numbers refer to [Borga, Gwynne and Wang, arXiv v1](https://arxiv.org/pdf/2612.18914v1). We count each numbered entry once. A clear misprint counts as an erratum. An additional argument for a valid step counts as a deviation. The one misprint below affects none of the three statements. The intended axiom set for their [proofs](../BusemannEntry/Solution.lean) is `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | --- | --- |
| Busemann functions for directed distances in bipolar-oriented planar maps, arXiv 2612.18914v1 | 1 | 5 |

## Busemann functions for directed distances in bipolar-oriented planar maps

### Errata

1. **Page 36, Lemma 4.2, proof of the second claim.** The proof takes the edge immediately after the last intersection point `y` and prints “e⁻ = x”. By the convention on page 10, `e⁻` is the initial vertex. The edge therefore has `e⁻ = y`, and the preceding sentence explicitly excludes `y = x`. This is a local typo. The second conjunct of [`lemma42_ae`](../BipolarBusemann/Internal/Section4/Lemma42Edge.lean) proves the stated non-reachability result. It does not formalize the typo itself.

### Deviations

1. **Pages 5–7 and 17–18, Definition 1.4 and Lemma 2.13.** Lean represents the half-plane map by the KMSW construction from the forward increments of a two-sided walk. The paper also describes the map by cutting the whole-plane map. [`lemma_2_13_submap`](../BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean) gives the almost sure edge identification. The weights satisfy (1.3)–(1.5).
2. **Pages 7–9, Theorem 1.6 and Proposition 1.8.** The paper names the boundary vertices and the two leftmost paths. Lean allows an individual lookup to fail and proves that all the required vertices exist almost surely. The boundary is indexed by integers. Both paths use natural numbers, identified with the nonnegative integers.
3. **Pages 7–9, Theorems 1.6 and 1.7 and Proposition 1.8.** Lean proves the existence of measurable versions of all three functions. The distributional and independence statements apply to every such version. Part (v) concerns the restriction of `X` to nonnegative indices. The last assertion compares the laws of the entire processes along the two leftmost paths.
4. **Page 7, Definition 1.5 and (1.12).** The public statements require eventual positive finite distance for each fixed index. The underlying proofs first use eventual reachability. Given a solution for that predicate, taking the two indices equal gives eventual finiteness. Injectivity excludes the starting vertex after at most one occurrence. [`ArxivV1.of_ae_existsAlong`](../BipolarBusemann/ArxivV1.lean) transfers existence and uniqueness and gives equivalence for all candidates on a common event of probability one. Reachability alone would allow unbounded longest-path lengths.
5. **Pages 42–43, Argument 4.9 and Proposition 1.8(v).** The paper uses reflection of unrooted maps. Lean tracks the reflected geodesic and its two sides explicitly. The proof of [`prop_1_8_v`](../BipolarBusemann/Internal/Anchors/prop_1_8_v.lean) uses [`sideMirror`](../BipolarBusemann/Internal/Section4/SideMirrorGeod.lean) to recover the two processes from independent sides. This adds proof detail without changing the independence claim.

## Proof route and scope

The transfer in item 4 and the reflection argument in item 5 explain the main proof differences here. The earlier draft is outside the count. In particular, v1 already states equality in distribution in Proposition 1.8(ii), assumes a positive normalizing constant in Lemma 2.19 and includes (1.3) in Lemma 3.11. Equation (3.11) on page 33 uses the restarted walk's own starting height. These are features of the cited version.

The other results of the paper are outside this submission's list of claims. Background references include [BG25 v2](https://arxiv.org/abs/2510.26123v2), [KMSW19 v2](https://arxiv.org/abs/1511.04068v2) and [GHS20](https://arxiv.org/abs/1711.00723). This record makes no independent errata assessment of those works.
