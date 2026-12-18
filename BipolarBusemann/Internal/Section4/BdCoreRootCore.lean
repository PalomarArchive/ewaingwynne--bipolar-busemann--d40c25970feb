module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdCoreRootEmb
public import BipolarBusemann.Internal.Section4.BdCoreRootHat

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

variable {ξ : ℤ → Step} {n : ℕ}

theorem rightOut_hat_half (hc : CmpCtx ξ n) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))))
    (ha : HatReach ξ n a) (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∃ e, rightOutHalf (Zhat (shiftSeq ξ (n : ℤ))) a.1 = some e ∧
      rightOutHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 = some (hatEdgeId ξ n e) := by
  by_cases hne : a.1 = endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false
  · refine ⟨lamId (Zhat (shiftSeq ξ (n : ℤ))) 0, ?_, ?_⟩
    · rw [hne]; exact rightOutHalf_root _
    · obtain ⟨i, σ, hiσ⟩ := a.2
      have h1 : (hatToHalf0 ξ n a).1 = endId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i) σ :=
        hatToHalf0_endId hc a i σ hiσ
      have h2 : endId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i) σ =
          endId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) 0) false :=
        (canon_endId_iff hc.hL hc.hR i 0 σ false).2 (by rw [hiσ]; exact hne)
      have h3 := (endId0_iff ξ n (jdict (shiftSeq ξ (n : ℤ)) i) (jdict (shiftSeq ξ (n : ℤ)) 0) σ false).2 h2
      rw [jdict_zero, add_zero] at h3
      rw [h1, h3, hatEdgeId_lam, jdict_zero, add_zero]
      exact rightOutHalf_root_shift hc
  · obtain ⟨i, σ, hiσ⟩ := a.2
    have hae : a = usedEnd ξ n i σ := Subtype.ext hiσ.symm
    subst hae
    exact rightOut_hat_half_of_ne hc _ ha hne ht

end BipolarBusemann.Internal.Section4

end
