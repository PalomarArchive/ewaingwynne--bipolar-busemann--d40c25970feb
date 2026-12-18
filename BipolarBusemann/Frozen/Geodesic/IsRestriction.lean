/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `IsRestriction`: `M'` is the restriction of `M` to the dart set
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def IsRestriction {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N'))
    (ι : Fin N' ↪ Fin N) : Prop :=
  (∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) ∧
  (∀ d, ∃ k, 0 < k ∧ M.rot^[k] (ι d) = ι (M'.rot d) ∧
      ∀ j, 0 < j → j < k → M.rot^[j] (ι d) ∉ Set.range ι) ∧
  (∀ d, M'.missing d ↔ M.missing (ι d)) ∧ (∀ d, M'.tail d ↔ M.tail (ι d))

end BipolarBusemann

end

end
