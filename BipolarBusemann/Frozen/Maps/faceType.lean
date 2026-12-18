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
# `faceType`: The face type of the face through the dart `d`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

def faceType {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (_hM : ∀ d, ¬ M.missing d) (d : Fin N) : ℕ × ℕ :=
  (Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ M.tail e},
   Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ M.tail e})

end BipolarBusemann

end

end
