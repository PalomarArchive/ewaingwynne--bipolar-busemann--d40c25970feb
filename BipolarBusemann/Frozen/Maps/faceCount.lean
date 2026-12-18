/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Maps.faceType

/-!
# `faceCount`: `f_{a,b}(M)`: the number of non-external faces of type `(a, b)` (
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def faceCount {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d) (a b : ℕ) : ℕ :=
  Nat.card {q : CombinatorialMap.FaceQuotient M.toCombinatorialMap //
    ∃ d, Quotient.mk _ d = q ∧ ¬ M.IsOuter d ∧ faceType M hM d = (a, b)}

end BipolarBusemann

end

end
