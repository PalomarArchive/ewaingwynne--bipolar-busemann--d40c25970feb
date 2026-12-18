# Source and third-party notices

The mathematical source is [Borga, Gwynne and Wang, arXiv v1](https://arxiv.org/abs/2612.18914v1).
The Lean proofs come from [the original development at 361c872](https://github.com/ewaingwynne/bipolar-busemann/tree/361c872b310e04b83e96ad1912e39993c416d0d3).
This extraction keeps the modules needed by the selected results and edits comments and spacing for readers.
Eleven definitions keep their original names and bodies, grouped in [StepCases](BipolarBusemann/Frozen/StepCases.lean) and [VertexRecursions](BipolarBusemann/Frozen/VertexRecursions.lean).
Their earlier module paths re-export these groups. This lets Lean generate the same pattern-matching helpers in the proof development and the single-file Challenge.
The comparison modules and registry documentation were added for this release.

The project code is offered under the [MIT license](LICENSE). The following source credits and third-party licenses remain in effect.

* [IIDShift](BipolarBusemann/Infrastructure/Walk/IIDShift.lean) and [StrongMarkov](BipolarBusemann/Infrastructure/Walk/StrongMarkov.lean) come from the author's earlier work on directed distances, revision `49cf5c9`. The namespaces and module paths were changed. The earlier repository is unnecessary for building this project.
* [DLQG1 at 5c4602b](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1) by Jacopo Borga is a pinned dependency. See its [Apache 2.0 license](third-party/DirectedDistances/LICENSE) and [NOTICE](third-party/DirectedDistances/NOTICE). Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
* [Challenge](BusemannEntry/Challenge.lean) reproduces the mathematical definitions of `sdp` and `ldp` from `DirectedDistances/DirectedPath/Distance.lean` and `LongestDistance.lean`. The surrounding section and documentation were adapted. The path type is qualified as `Quiver.Path`, and the supremum instance used by the original longest-distance definition is explicit.
* [SeamAcyclic](BipolarBusemann/Internal/CutGlue/SeamAcyclic.lean) uses `seam_reach_lifts` from DLQG1's `DirectedDistances/PlanarMap/PlanarPathGlueBasePackage.lean` with changed visibility. [SeparationCover](BipolarBusemann/Internal/CutGlue/SeparationCover.lean) adapts the arc-closure argument of the planar path cut to general faces.
* The release process used Scott Armstrong's [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20). Dependency code pulled by Lake retains its own terms.

The paper and its figures are cited separately and are outside the scope of the project license.
