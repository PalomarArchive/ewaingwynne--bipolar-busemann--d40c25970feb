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
public import BipolarBusemann.Frozen.Maps.MapWM
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.faceSideHalf
public import BipolarBusemann.Frozen.KMSW.KSubDM
public import BipolarBusemann.Frozen.Maps.MapWM_ofRel

/-!
# `sliceMap`: The finite slice between the infinite paths `p` and `q` of `M_{0,∞}` up to their ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def sliceMap (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) (o : ℕ) : Option MapWM :=
  MapWM.ofRel fun _ M => ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k)
    ({e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e} ∪
      {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}) ∅ o M)

end BipolarBusemann

end

end
