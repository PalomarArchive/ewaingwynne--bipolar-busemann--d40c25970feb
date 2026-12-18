module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.BipolarBoundaryData
public import BipolarBusemann.Internal.Maps.FaceShape

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

/-- A marked map: the completed map `B` (no missing edges, `B.tail` = reference orientation), the set `miss`
of KMSW-missing edges (an `edgeInv`-invariant predicate on darts, see `QMap.IsQ.miss_iff`) and the four
boundary lists, each edge listed by its forward dart. -/
structure QMap (D : Type*) [Fintype D] [DecidableEq D] where
  B : DirectedMapWithMissing D
  miss : D → Prop
  UL : List D
  UR : List D
  LR : List D
  LL : List D

namespace QMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The list of darts of the external face: `UL ++ UR ++ (reverse LR)⁻¹ ++ (reverse LL)⁻¹`. -/
def outerList (M : QMap D) : List D :=
  M.UL ++ M.UR ++ M.LR.reverse.map M.B.edgeInv ++ M.LL.reverse.map M.B.edgeInv

/-- `l` is (a rotation of the list of) one whole cycle of the permutation `φ`: non-empty, `Nodup`, and each
entry is followed cyclically by its `φ`-image. -/
def IsCycleList (φ : Equiv.Perm D) (l : List D) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ ∀ i (h : i < l.length), φ l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))

/-- The intrinsic class `Q` (the oracle's `q_markings`), see the module docstring. -/
structure IsQ (M : QMap D) : Prop where
  noMissing : ∀ d, ¬ M.B.missing d
  planar : M.B.toCombinatorialMap.IsPlanar
  acyclic : M.B.IsAcyclic
  source : ∃ u : MapVertex M.B, FaceShape.IsSrc M.B u ∧ (∀ w, FaceShape.IsSrc M.B w → w = u) ∧
    ∀ d, M.UL.head? = some d → dartTailVertex M.B d = u
  sink : ∃ t : MapVertex M.B, FaceShape.IsSnk M.B t ∧ (∀ w, FaceShape.IsSnk M.B w → w = t) ∧
    ∀ d, (M.UL ++ M.UR).getLast? = some d → dartHeadVertex M.B d = t
  fwd : ∀ d ∈ M.UL ++ M.UR ++ M.LR ++ M.LL, M.B.tail d
  ul_ne : M.UL ≠ []
  lr_ne : M.LR ≠ []
  outer_cycle : IsCycleList M.B.toCombinatorialMap.faceSucc M.outerList
  outer_mem : M.B.outer ∈ M.outerList
  disj : (M.UR ++ M.LL).Nodup ∧ ∀ d ∈ M.UR ++ M.LL, d ∉ M.UL ∧ d ∉ M.LR
  miss_iff : ∀ d, M.miss d ↔
    (d ∈ M.UR ∨ d ∈ M.LL ∨ M.B.edgeInv d ∈ M.UR ∨ M.B.edgeInv d ∈ M.LL)
  p3_ur : ∀ d ∈ M.UR, ∀ e, M.B.tail e →
    dartTailVertex M.B e = dartTailVertex M.B d → e = d
  p3_ll : ∀ d ∈ M.LL, ∀ e, M.B.tail e →
    dartHeadVertex M.B e = dartHeadVertex M.B d → e = d

/-- The class `Q1` of the cone walks: no missing lower-left edges. -/
def IsQ1 (M : QMap D) : Prop := M.IsQ ∧ M.LL = []

/-- The final maps: bipolar maps with no missing edges, `UL`/`LR` the two boundary paths. -/
def IsFinal (M : QMap D) : Prop := M.IsQ ∧ M.UR = [] ∧ M.LL = []

/-- The number of present (not missing) edges, as the number of present forward darts. -/
noncomputable def present (M : QMap D) : ℕ := by
  classical
  exact (Finset.univ.filter fun d => M.B.tail d ∧ ¬ M.miss d).card

/-- `QMap.IsQ` makes the completed map satisfy the hypotheses of the face-shape lemma `K2`. -/
theorem fsHyp_of_isQ {M : QMap D} (h : M.IsQ) : FaceShape.FSHyp M.B :=
  ⟨h.noMissing, h.planar, h.acyclic,
    by obtain ⟨u, hu, hu', -⟩ := h.source; exact ⟨u, hu, hu'⟩,
    by obtain ⟨t, ht, ht', -⟩ := h.sink; exact ⟨t, ht, ht'⟩⟩

end QMap

end BipolarBusemann

end
