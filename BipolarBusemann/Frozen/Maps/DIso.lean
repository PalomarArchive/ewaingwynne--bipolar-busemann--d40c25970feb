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
# `DIso`: An isomorphism of finite directed maps with missing edges
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

structure DIso {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N')) where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (M.edgeInv d) = M'.edgeInv (e d)
  rot : ∀ d, e (M.rot d) = M'.rot (e d)
  missing : ∀ d, M.missing d ↔ M'.missing (e d)
  tail : ∀ d, M.tail d ↔ M'.tail (e d)
  outer : ∀ d, M.IsOuter d ↔ M'.IsOuter (e d)

end BipolarBusemann

end

end
