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
# `RFMapOn`: A finite rooted flagged rotation system on an arbitrary finite dart type `D`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

structure RFMapOn (D : Type) [Fintype D] [DecidableEq D] where
  edgeInv : Equiv.Perm D
  inv_invol : ∀ d, edgeInv (edgeInv d) = d
  inv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm D
  missing : D → Bool
  tail : D → Bool
  missing_inv : ∀ d, missing d = missing (edgeInv d)
  tail_missing : ∀ d, missing d = true → tail d = false
  tail_inv : ∀ d, missing d = false → tail d = !tail (edgeInv d)
  root : D

end BipolarBusemann

end

end
