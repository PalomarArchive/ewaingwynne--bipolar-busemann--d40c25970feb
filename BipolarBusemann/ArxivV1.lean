module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Definition 1.5 of [arXiv:2612.18914v1](https://arxiv.org/pdf/2612.18914v1#page=7)

The arXiv definition tests sequences with eventually positive finite distances for each fixed
vertex. The original Lean results test eventual reachability and prove finiteness as part of
(1.12). The diagonal case of (1.12) and injectivity give the arXiv condition.

`of_existsAlong` transfers existence, uniqueness and the predicate for every candidate function.
It applies pointwise to the almost sure conclusions for x, y and z in Theorem 1.6 and
Proposition 1.8. The proof works for both distance choices, with no extra assumption on the map.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.ArxivV1

open Filter MeasureTheory

variable {V : Type*} [Quiver V] {X : XDPKind} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K}
  {u : ℤ → V}

/-- Definition 1.5(1). The value `some n` of `fin?` records a finite distance. -/
def Admissible (X : XDPKind) (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in atTop,
    ∃ n : ℕ, 0 < n ∧ X.fin? (u k) (w j) = some n

/-- Definition 1.5(2), including the normalization and (1.12). -/
def IsBusemann (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible X K u w → ∀ k k' : K, ∀ᶠ j in atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧
      U k' - U k = (m : ℤ) - n

private theorem path_of_fin {a b : V} {n : ℕ} (h : X.fin? a b = some n) :
    ∃ p : Quiver.Path a b, p.length = n := by
  classical
  have hd : X.dist a b = ((n : ℕ∞) : WithBot ℕ∞) := by
    unfold XDPKind.fin? at h
    split at h
    · rename_i hex
      rw [← Option.some.inj h]
      exact hex.choose_spec
    · contradiction
  cases X with
  | ldp =>
    change DirectedDistances.ldp a b = ((n : ℕ∞) : WithBot ℕ∞) at hd
    rcases DirectedDistances.ldp_trichotomy a b with hbot | ⟨_, _, p, hp, _⟩ | ⟨_, htop⟩
    · rw [hd] at hbot
      exact absurd hbot.2 (by simp)
    · rw [hd] at hp
      exact ⟨p, by exact_mod_cast hp.symm⟩
    · rw [hd] at htop
      exact absurd htop (by
        simp only [← WithBot.coe_top, WithBot.coe_inj]
        exact ENat.natCast_ne_top n)
  | sdp =>
    change ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞) = _ at hd
    have hs := WithBot.coe_inj.mp hd
    have hr : Quiver.Reachable a b := by
      by_contra hn
      exact ENat.natCast_ne_top n (hs.symm.trans
        (DirectedDistances.sdp_eq_top_iff_not_reachable.mpr hn))
    obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hr
    exact ⟨p, by exact_mod_cast hp.trans hs⟩

omit [Quiver V] in
private theorem eventually_ne (w : ℕ+ → V) (hw : Function.Injective w) (a : V) :
    ∀ᶠ j in atTop, a ≠ w j := by
  by_cases h : ∃ i, a = w i
  · obtain ⟨i, rfl⟩ := h
    rw [Filter.eventually_atTop]
    refine ⟨i + 1, fun j hj he => ?_⟩
    exact (ne_of_lt (lt_of_lt_of_le (PNat.lt_add_one_iff.2 le_rfl) hj)) (hw he)
  · exact Eventually.of_forall fun j he => h ⟨j, he⟩

/-- The existence of a solution supplies finiteness even for longest directed paths. -/
theorem admissible_iff {U : K → ℤ} (hU : BipolarBusemann.IsBusemann X K h0 u U)
    (w : ℕ+ → V) : Admissible X K u w ↔ BipolarBusemann.Admissible K u w := by
  constructor
  · rintro ⟨hi, hw⟩
    refine ⟨hi, fun k hk => ?_⟩
    filter_upwards [hw k hk] with j hj
    obtain ⟨_, _, hn⟩ := hj
    obtain ⟨p, _⟩ := path_of_fin hn
    exact ⟨p⟩
  · intro hw
    refine ⟨hw.1, fun k hk => ?_⟩
    filter_upwards [hU.2 w hw ⟨k, hk⟩ ⟨k, hk⟩, eventually_ne w hw.1 (u k)] with j hj hne
    obtain ⟨_, n, _, hn, _⟩ := hj
    obtain ⟨p, hp⟩ := path_of_fin hn
    exact ⟨n, Nat.pos_of_ne_zero fun hz => hne (p.eq_of_length_zero (hp.trans hz)), hn⟩

/-- Definition 1.5 for the vertices enumerated by `v`, before taking the almost sure event. -/
def BusemannExistsAlong (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (ζ : ℕ → Step) (v : ℤ → Option ℕ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧
    (∃ w, Admissible (V := HalfPlane ζ) X K u w) ∧
    ∃! U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U

/-- The arXiv predicate on a specified candidate for the Busemann function. -/
def BusemannAlong (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (ζ : ℕ → Step) (v : ℤ → Option ℕ) (U : K → ℤ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧
    IsBusemann (V := HalfPlane ζ) X K h0 u U

private theorem solution_congr {u' : ℤ → V} (he : ∀ k ∈ K, u k = u' k) (U : K → ℤ) :
    BipolarBusemann.IsBusemann X K h0 u U ↔ BipolarBusemann.IsBusemann X K h0 u' U := by
  have ha : ∀ w, BipolarBusemann.Admissible K u w ↔ BipolarBusemann.Admissible K u' w := by
    intro w
    unfold BipolarBusemann.Admissible
    refine and_congr Iff.rfl (forall₂_congr fun k hk => ?_)
    rw [he k hk]
  unfold BipolarBusemann.IsBusemann
  refine and_congr Iff.rfl (forall_congr' fun w => ?_)
  rw [ha w]
  refine imp_congr_right fun _ => forall_congr' fun k => forall_congr' fun k' => ?_
  rw [he k k.2, he k' k'.2]

/-- Transfer the complete existence statement to v1. The second conclusion allows the same
measurable versions and the same increment statements to be used in either formulation. -/
theorem of_existsAlong {ζ : ℕ → Step} {v : ℤ → Option ℕ}
    (h : BipolarBusemann.BusemannExistsAlong X K h0 ζ v) :
    BusemannExistsAlong X K h0 ζ v ∧
      ∀ U, BusemannAlong X K h0 ζ v U ↔ BipolarBusemann.BusemannAlong X K h0 ζ v U := by
  obtain ⟨a, ha, ⟨w, hw⟩, U, hU, huniq⟩ := h
  have same (b : ℤ → HalfPlane ζ) (hb : ∀ k ∈ K, v k = some (show ℕ from b k)) (F : K → ℤ) :
      IsBusemann (V := HalfPlane ζ) X K h0 b F ↔
        BipolarBusemann.IsBusemann (V := HalfPlane ζ) X K h0 b F := by
    have he : ∀ k ∈ K, a k = b k :=
      fun k hk => Option.some.inj ((ha k hk).symm.trans (hb k hk))
    have hbU := (solution_congr (V := HalfPlane ζ) (X := X) (h0 := h0) he U).mp hU
    unfold IsBusemann BipolarBusemann.IsBusemann
    simp only [admissible_iff hbU]
  constructor
  · exact ⟨a, ha, ⟨w, (admissible_iff hU w).mpr hw⟩, U, (same a ha U).mpr hU,
      fun F hF => huniq F ((same a ha F).mp hF)⟩
  · intro F
    constructor
    · rintro ⟨b, hb, hF⟩
      exact ⟨b, hb, (same b hb F).mp hF⟩
    · rintro ⟨b, hb, hF⟩
      exact ⟨b, hb, (same b hb F).mpr hF⟩

/-- Almost sure form for Theorem 1.6 and Proposition 1.8. The event is common to all
candidate functions, so the equivalence also applies to random candidates. -/
theorem of_ae_existsAlong {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ζ : Ω → ℕ → Step} {v : Ω → ℤ → Option ℕ}
    (h : ∀ᵐ ξ ∂μ, BipolarBusemann.BusemannExistsAlong X K h0 (ζ ξ) (v ξ)) :
    (∀ᵐ ξ ∂μ, BusemannExistsAlong X K h0 (ζ ξ) (v ξ)) ∧
    ∀ᵐ ξ ∂μ, ∀ U, BusemannAlong X K h0 (ζ ξ) (v ξ) U ↔
      BipolarBusemann.BusemannAlong X K h0 (ζ ξ) (v ξ) U :=
  ⟨h.mono fun _ hx => (of_existsAlong hx).1, h.mono fun _ hx => (of_existsAlong hx).2⟩

end BipolarBusemann.ArxivV1

end

end
