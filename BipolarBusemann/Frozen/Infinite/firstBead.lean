/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.ulEntry
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf
public import BipolarBusemann.Frozen.KMSW.KSubDM
public import BipolarBusemann.Frozen.Maps.MAll_ofRel
public import BipolarBusemann.Frozen.Infinite.firstCutIdx
public import BipolarBusemann.Frozen.Infinite.leftBdyEdges
public import BipolarBusemann.Frozen.Infinite.rightBdyEdges

/-!
# `firstBead`: The first bead `D` of the quadrant map built from `ζ`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def firstBead (ζ : ℕ → Step) : Option MAll :=
  MAll.ofRel fun _ M => ∃ i j e0, firstCutIdx ζ = some (i, j) ∧ ulEntry ζ 0 = some e0 ∧
    ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k)
      (SideEdgesHalf ζ (leftBdyEdges ζ i ∪ rightBdyEdges ζ j) true) ∅ (2 * e0) M)

end BipolarBusemann

end

end
