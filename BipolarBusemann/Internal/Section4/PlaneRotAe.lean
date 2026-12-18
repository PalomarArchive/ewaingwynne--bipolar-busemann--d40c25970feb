module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotHat
public import BipolarBusemann.Internal.Section4.BR2QAe

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory

theorem bh_hatMap_of_link (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    (∀ (n : ℤ) (k : ℕ), S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n) →
      ∀ n : ℤ, hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n := by
  filter_upwards [ae_goodSeq_all W] with ξ hG hlink n
  exact hatMap_eq_planeSubBall_of_link (hG n) (hlink n)

/-- The first-return rotation clause for the stage embedding of a whole run: the stage `stageN ζ n` embeds in
`stageN ζ' (δ + n)`, and the first return of the rotation of the larger stage to the images of the darts of the
smaller one is the image of its rotation (also at outer-cycle darts). -/
theorem embV_run_rot_firstRet {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (n : ℕ) :
    ∃ π ψ : ℕ → ℕ, EmbV (stageN ζ n) (stageN ζ' (δ + n)) π ψ ∧
      (∀ t ≤ n, π (lamId ζ t) = lamId ζ' (δ + t)) ∧
      ∀ d, d < 2 * (stageN ζ n).E.length →
        ∃ m, 0 < m ∧ (stageN ζ' (δ + n)).rotIter? m (pD π d) = ((stageN ζ n).leftNb d).map (pD π) ∧
          ∀ j, 0 < j → j < m → ∀ z, (stageN ζ' (δ + n)).rotIter? j (pD π d) = some z →
            ∀ w, w < 2 * (stageN ζ n).E.length → z ≠ pD π w := by
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run δ hζ n
  refine ⟨π, ψ, hV, hlam, fun d hd => ?_⟩
  have hq : QExtra (stageN ζ n) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  exact hV.rot_firstRet (good_stageN ζ n) (good_stageN ζ' (δ + n)) hq hd

end BipolarBusemann.Internal.Section4

end
