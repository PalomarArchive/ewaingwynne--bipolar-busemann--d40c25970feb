module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatMeasFace
public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Internal.LocalLimit.MeasSub
public import BipolarBusemann.Frozen.Quadrant.hatMap
public import BipolarBusemann.Frozen.Quadrant.hatMap_prime

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- `Meas.measurable_ballOfSub` for an optional root with measurable level sets: on `{ρ = none}` the value is
`none`. -/
theorem measurable_bind_ballOfSub {D Xm : (ℕ → Step) → Set ℕ} {ρ : (ℕ → Step) → Option ℕ}
    (hD : ∀ e, MeasurableSet {ζ | e ∈ D ζ}) (hX : ∀ e, MeasurableSet {ζ | e ∈ Xm ζ})
    (hρ : QbMeasOpt ρ) :
    Measurable fun ζ => (ρ ζ).bind fun e => ballOfSub ζ (D ζ) (Xm ζ) e := by
  have hn : ∀ n : ℕ, Measurable fun ζ => ballOfSub ζ (D ζ) (Xm ζ) n := fun n =>
    Meas.measurable_ballOfSub (ρ := fun _ => n) hD hX measurable_const
  intro S hS
  have : (fun ζ => (ρ ζ).bind fun e => ballOfSub ζ (D ζ) (Xm ζ) e) ⁻¹' S =
      (⋃ n : ℕ, {ζ | ρ ζ = some n} ∩ (fun ζ => ballOfSub ζ (D ζ) (Xm ζ) n) ⁻¹' S) ∪
        ({ζ | ρ ζ = none} ∩ {_ζ | (none : Option LocalMap) ∈ S}) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    cases h : ρ ζ with
    | none => simp
    | some n => simp
  rw [this]
  exact (MeasurableSet.iUnion fun n => (hρ n).inter (hn n hS)).union
    (hρ.none_set.inter (MeasurableSet.const _))

theorem hm_measurableSet_lamId (k e : ℕ) : MeasurableSet {ζ | lamId ζ k = e} := by
  have := qbMeasOpt_stage (fun s => some s.active) k e
  simpa [lamId] using this

theorem hm_measurableSet_isActive (e : ℕ) : MeasurableSet {ζ | IsActiveEdge ζ e} := by
  have : {ζ | IsActiveEdge ζ e} = ⋃ k : ℕ, {ζ | lamId ζ k = e} := by
    ext ζ; simp [IsActiveEdge]
  rw [this]
  exact MeasurableSet.iUnion fun k => hm_measurableSet_lamId k e

/-- **`hatMap` is measurable.** -/
theorem measurable_hatMap : Measurable hatMap := by
  have hρ : Measurable fun ζ : ℕ → Step => lamId ζ 0 := by
    have : (fun ζ : ℕ → Step => lamId ζ 0) = fun _ => (stageN (fun _ => Step.east) 0).active := by
      funext ζ; rfl
    rw [this]; exact measurable_const
  have hD : ∀ e, MeasurableSet {ζ : ℕ → Step | e ∈ {e | IsActiveEdge ζ e ∧
      e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}} := fun e =>
    (hm_measurableSet_isActive e).inter (hm_measurableSet_sideEdges false e)
  exact Meas.measurable_ballOfSub (D := fun ζ => {e | IsActiveEdge ζ e ∧
      e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}) (Xm := fun _ => ∅) (ρ := fun ζ => lamId ζ 0)
    hD (fun e => MeasurableSet.empty) hρ

/-- **`hatMap'` is measurable.** -/
theorem measurable_hatMap' : Measurable hatMap' := by
  have hρ : QbMeasOpt fun ζ => leftOutHalf ζ (endId ζ 0 false) := by
    have : (fun ζ => leftOutHalf ζ (endId ζ 0 false)) =
        fun ζ => leftOutHalf ζ (endId (fun _ => Step.east) 0 false) := by
      funext ζ; rw [hm_endId_zero ζ false]
    rw [this]; exact qbMeasOpt_leftOutHalf _
  exact measurable_bind_ballOfSub (D := fun ζ => SideEdgesHalf ζ (betaEdgesHalf ζ) true)
    (Xm := fun ζ => betaEdgesHalf ζ) (ρ := fun ζ => leftOutHalf ζ (endId ζ 0 false))
    (hm_measurableSet_sideEdges true) hm_measurableSet_betaEdgesHalf hρ

theorem measurable_hatMap_shift (n : ℤ) : Measurable fun ξ : ℤ → Step => hatMap (shiftSeq ξ n) :=
  measurable_hatMap.comp (measurable_shiftSeq n)

theorem measurable_hatMap'_shift (n : ℤ) : Measurable fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n) :=
  measurable_hatMap'.comp (measurable_shiftSeq n)

end BipolarBusemann.Internal.Section4

end
