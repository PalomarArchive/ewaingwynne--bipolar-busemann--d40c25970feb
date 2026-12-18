module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueMain

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

theorem restrPartIso_glue_chain {T S S' : KState} {D D' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r R : ℕ} (L : List ℕ) (hL : 0 < L.length)
    (hR : r + L.length + 1 ≤ R)
    (h₂ : RestrPartIso R S S' D ∅ D' ∅ ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ L)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ L))
    (h0 : StageNext S D ρ (2 * L[0])) (h0' : StageNext S' D' ρ' (2 * L[0]))
    (hch : ∀ i (hi : i + 1 < L.length), StageNext S D (2 * L[i] + 1) (2 * L[i + 1]))
    (hch' : ∀ i (hi : i + 1 < L.length), StageNext S' D' (2 * L[i] + 1) (2 * L[i + 1]))
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ L ∧ T.vt s = T.vt d)
    (hflag : ∀ e, e < T.E.length →
      ((S'.E[e]?.map ERec.missing) = some true ↔ (S.E[e]?.map ERec.missing) = some true))
    (hpres : ∀ d, SideReachId S D ∅ ρ R d → 2 * T.E.length ≤ d →
      (S.E[d / 2]?.map ERec.missing) ≠ some true) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) ∅ ({e | e < T.E.length} ∪ D') ∅ ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  have Sp := restrSpec_of_restrPartIso h₂
  have hρ : SideReachId S D ∅ ρ 0 ρ := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
    exact SideReachId.root K0
  have key : ∀ i (hi : i < L.length), SideReachId S D ∅ ρ i (2 * L[i]) ∧ f₂ (2 * L[i]) = 2 * L[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨hρ.next h0, ?_⟩
      have h1 := Sp.next ρ (hρ.mono (Nat.zero_le _)) _ h0
      rw [Sp.root] at h1
      exact h1.unique h0'
    | succ i ih =>
      intro hi
      obtain ⟨hr, hf⟩ := ih (by omega)
      have hx : SideReachId S D ∅ ρ (i + 1) (2 * L[i] + 1) := by
        have := hr.xor; rwa [xor1_even] at this
      have hfx : f₂ (2 * L[i] + 1) = 2 * L[i] + 1 := by
        have := Sp.inv _ (hr.mono (by omega))
        rwa [xor1_even, hf, xor1_even] at this
      refine ⟨hx.next (hch i hi), ?_⟩
      have h1 := Sp.next _ (hx.mono (by omega)) _ (hch i hi)
      rw [hfx] at h1
      exact h1.unique (hch' i hi)
  refine restrPartIso_glue (Sh := {e | e ∈ L}) (M := L.length) G G' hR h₂ hSh hSh' ?_ hanc hflag hpres
  intro d hd hdL
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hdL
  obtain ⟨hr, hf⟩ := key i hi
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · have hc : L[i] = c := by omega
    rw [← hc]
    exact ⟨hr.mono (by omega), hf⟩
  · have hc : L[i] = c := by omega
    rw [← hc]
    refine ⟨?_, ?_⟩
    · have := hr.xor; rw [xor1_even] at this
      exact this.mono (by omega)
    · have := Sp.inv _ (hr.mono (by omega))
      rwa [xor1_even, hf, xor1_even] at this

end KState

end BipolarBusemann

end
