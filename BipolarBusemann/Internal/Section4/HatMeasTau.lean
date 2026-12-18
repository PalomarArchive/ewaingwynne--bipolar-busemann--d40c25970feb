module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatMeasMain
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.GeoRoot

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

theorem aemeasurable_hatMap_shift (μ : Measure (ℤ → Step)) (n : ℤ) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n)) μ :=
  (measurable_hatMap_shift n).aemeasurable

theorem aemeasurable_hatMap'_shift (μ : Measure (ℤ → Step)) (n : ℤ) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) μ :=
  (measurable_hatMap'_shift n).aemeasurable

/-- The stopped one-sided versions are measurable (everywhere). -/
theorem measurable_hatMap_stopped (k : ℤ) :
    Measurable fun ζ : ℕ → Step => hatMap (shiftN (tauStop k ζ).toNat ζ) :=
  measurable_hatMap.comp (measurable_shiftTau (isCoordStoppingTime_tauStop k))

theorem measurable_hatMap'_stopped (k : ℤ) :
    Measurable fun ζ : ℕ → Step => hatMap' (shiftN (tauStop k ζ).toNat ζ) :=
  measurable_hatMap'.comp (measurable_shiftTau (isCoordStoppingTime_tauStop k))

/-- `hatMap` at the random time `τ_k` is `W.lawZ`-a.e. measurable. -/
theorem aemeasurable_hatMap_tauZ (W : Weights) (k : ℤ) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap (shiftSeq ξ (tauZ ξ k))) W.lawZ := by
  have hm : Measurable fun ξ : ℤ → Step =>
      hatMap (shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0)) :=
    (measurable_hatMap_stopped k).comp zl_measurable_shift0
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_shiftSeq_tauZ W k] with ξ h
  rw [h]

theorem aemeasurable_hatMap'_tauZ (W : Weights) (k : ℤ) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ (tauZ ξ k))) W.lawZ := by
  have hm : Measurable fun ξ : ℤ → Step =>
      hatMap' (shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0)) :=
    (measurable_hatMap'_stopped k).comp zl_measurable_shift0
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_shiftSeq_tauZ W k] with ξ h
  rw [h]

/-- `hatMap` at `τ₁` (`tau1Z`) is `W.lawZ`-a.e. measurable. -/
theorem aemeasurable_hatMap_tau1Z (W : Weights) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap (shiftSeq ξ (tau1Z ξ))) W.lawZ :=
  aemeasurable_hatMap_tauZ W 1

/-- `hatMap'` at `τ₁` (`tau1Z`) is `W.lawZ`-a.e. measurable. -/
theorem aemeasurable_hatMap'_tau1Z (W : Weights) :
    AEMeasurable (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ (tau1Z ξ))) W.lawZ :=
  aemeasurable_hatMap'_tauZ W 1

/-- The pair `(hatMap, hatMap')` at `τ₁` is `W.lawZ`-a.e. measurable. -/
theorem aemeasurable_hatPair_tau1Z (W : Weights) :
    AEMeasurable (fun ξ : ℤ → Step =>
      (hatMap (shiftSeq ξ (tau1Z ξ)), hatMap' (shiftSeq ξ (tau1Z ξ)))) W.lawZ :=
  (aemeasurable_hatMap_tau1Z W).prodMk (aemeasurable_hatMap'_tau1Z W)

/-- The pair `(hatMap, hatMap')` at a fixed shift is measurable. -/
theorem measurable_hatPair_shift (n : ℤ) :
    Measurable fun ξ : ℤ → Step => (hatMap (shiftSeq ξ n), hatMap' (shiftSeq ξ n)) :=
  (measurable_hatMap_shift n).prodMk (measurable_hatMap'_shift n)

end BipolarBusemann.Internal.Section4

end
