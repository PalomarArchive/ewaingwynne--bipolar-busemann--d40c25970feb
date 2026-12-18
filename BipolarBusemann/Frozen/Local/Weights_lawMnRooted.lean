/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Weights_massMn
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceLocalMap
public import BipolarBusemann.Frozen.Local.LocalMap_ofRooted
public import BipolarBusemann.Frozen.Local.rfRootedAt

/-!
# `Weights.lawMnRooted`: The law, on `LocalMap`, of the random `Ω`-weighted bipolar-oriented planar map `M_n` with ...
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

open Classical in

def Weights.lawMnRooted (W : Weights) (n ℓ r : ℕ) : Measure LocalMap :=
  (W.massMn n ℓ r)⁻¹ • Measure.sum fun c : Mnlr n ℓ r => (weight W.ω c : ℝ≥0∞) •
    ((Nat.card {M : Rep n ℓ r // Quotient.mk (isoSetoid n ℓ r) M = c} : ℝ≥0∞)⁻¹ •
      Measure.sum fun M : {M : Rep n ℓ r // Quotient.mk (isoSetoid n ℓ r) M = c} =>
        (n : ℝ≥0∞)⁻¹ • Measure.sum fun d : {d : Fin (2 * n) // M.1.1.tail d ∧ ¬ M.1.1.missing d} =>
          Measure.dirac (LocalMap.ofRooted (rfRootedAt M.1.1 d.1)))

end BipolarBusemann

end

end
