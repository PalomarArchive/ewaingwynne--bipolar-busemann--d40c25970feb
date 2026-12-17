# Busemann functions for directed distances in bipolar-oriented planar maps

This repository formalizes the results of **[arXiv:2612.18914v1](https://arxiv.org/abs/2612.18914v1)**
by Jacopo Borga, Ewain Gwynne and Yuanzheng Wang in Lean 4.

The [paper-to-Lean guide](RESULTS.md) links each of the 35 proved theorem statements to the
corresponding page of [the arXiv paper](https://arxiv.org/pdf/2612.18914v1) and to its Lean source.
The main results are Theorems 1.6 and 1.7 and Proposition 1.8.

[Definition 1.5 in arXiv v1](https://arxiv.org/pdf/2612.18914v1#page=7) requires eventually
positive, finite directed distances. [`ArxivV1.lean`](BipolarBusemann/ArxivV1.lean) proves that
the formalized existence and uniqueness results hold with this condition for both longest and
shortest directed paths. The same Busemann functions satisfy the increment and independence results.

The [November draft](source/busemann.pdf) and its [transcript](source/paper.txt) remain in
`source/` to preserve the line references and checksums from the original proof audits.
