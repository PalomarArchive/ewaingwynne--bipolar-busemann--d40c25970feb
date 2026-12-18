module

public import BipolarBusemann.ArxivV1
public import BipolarBusemann.Frozen.Anchors.thm_1_6
public import BipolarBusemann.Frozen.Anchors.thm_1_7_i
public import BipolarBusemann.Frozen.Anchors.thm_1_7_ii
public import BipolarBusemann.Frozen.Anchors.thm_1_7_iii
public import BipolarBusemann.Frozen.Anchors.thm_1_7_iv
public import BipolarBusemann.Frozen.Anchors.prop_1_8_exists_y
public import BipolarBusemann.Frozen.Anchors.prop_1_8_i
public import BipolarBusemann.Frozen.Anchors.prop_1_8_ii
public import BipolarBusemann.Frozen.Anchors.prop_1_8_iii
public import BipolarBusemann.Frozen.Anchors.prop_1_8_iv
public import BipolarBusemann.Frozen.Anchors.prop_1_8_v
public import BipolarBusemann.Frozen.Anchors.prop_1_8_exists_z
public import BipolarBusemann.Frozen.Anchors.prop_1_8_law_z

/-! # Main results with the admissibility condition of arXiv v1 -/

public section
noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace BipolarBusemann.Palomar
/-- Theorem 1.6. Almost sure existence, uniqueness and a measurable version on the boundary. -/
theorem thm_1_6 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) := by
  have ho := BipolarBusemann.thm_1_6 W xdp
  have ha := ArxivV1.of_ae_existsAlong ho.1
  obtain ⟨F, hF, hB⟩ := ho.2
  refine ⟨ha.1, F, hF, ?_⟩
  filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mpr hb

/-- Theorem 1.7(i). Independence of all boundary increments. -/
theorem thm_1_7_i (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ := by
  refine BipolarBusemann.thm_1_7_i W xdp X hX ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.thm_1_6 W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Theorem 1.7(ii). Identical increment laws on each side of zero separately. -/
theorem thm_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) := by
  refine BipolarBusemann.thm_1_7_ii W xdp X hX ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.thm_1_6 W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Theorem 1.7(iii). Almost sure increment bounds for each distance. -/
theorem thm_1_7_iii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) := by
  refine BipolarBusemann.thm_1_7_iii W xdp X hX ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.thm_1_6 W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Theorem 1.7(iv). Nondegeneracy at index one. -/
theorem thm_1_7_iv (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} := by
  refine BipolarBusemann.thm_1_7_iv W xdp X hX ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.thm_1_6 W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8. Existence, uniqueness and a measurable version along the leftmost path from the root tail. -/
theorem prop_1_8_exists_y (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat) := by
  have ho := BipolarBusemann.prop_1_8_exists_y W xdp
  have ha := ArxivV1.of_ae_existsAlong ho.1
  obtain ⟨F, hF, hB⟩ := ho.2
  refine ⟨ha.1, F, hF, ?_⟩
  filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mpr hb

/-- Proposition 1.8(i). Independence of the path increments. -/
theorem prop_1_8_i (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ := by
  refine BipolarBusemann.prop_1_8_i W xdp Y hY ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8(ii). Identical distributions of the path increments. -/
theorem prop_1_8_ii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ := by
  refine BipolarBusemann.prop_1_8_ii W xdp Y hY ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8(iii). Almost sure bounds on the path increments. -/
theorem prop_1_8_iii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) := by
  refine BipolarBusemann.prop_1_8_iii W xdp Y hY ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8(iv). Nondegeneracy at index one on this path. -/
theorem prop_1_8_iv (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} := by
  refine BipolarBusemann.prop_1_8_iv W xdp Y hY ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8(v). Independence from the boundary process restricted to nonnegative indices. -/
theorem prop_1_8_v (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by
  refine BipolarBusemann.prop_1_8_v W xdp X hX ?_ Y hY ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.thm_1_6 W xdp).1
    filter_upwards [ha.2, hBX] with ξ heq hb using (heq _).mp hb
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hBY] with ξ heq hb using (heq _).mp hb

/-- Proposition 1.8. Existence, uniqueness and a measurable version along the path from boundary index −1. -/
theorem prop_1_8_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) := by
  have ho := BipolarBusemann.prop_1_8_exists_z W xdp
  have ha := ArxivV1.of_ae_existsAlong ho.1
  obtain ⟨F, hF, hB⟩ := ho.2
  refine ⟨ha.1, F, hF, ?_⟩
  filter_upwards [ha.2, hB] with ξ heq hb using (heq _).mpr hb

/-- Proposition 1.8. Equality in law of the two entire one-sided processes. -/
theorem prop_1_8_law_z (W : Weights) (xdp : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ := by
  refine BipolarBusemann.prop_1_8_law_z W xdp Y hY ?_ Y₁ hY₁ ?_
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_y W xdp).1
    filter_upwards [ha.2, hBY] with ξ heq hb using (heq _).mp hb
  · have ha := ArxivV1.of_ae_existsAlong (BipolarBusemann.prop_1_8_exists_z W xdp).1
    filter_upwards [ha.2, hBY₁] with ξ heq hb using (heq _).mp hb


end BipolarBusemann.Palomar
end
end
