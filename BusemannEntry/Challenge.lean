module
public import Mathlib
/-! # Directed Busemann functions on the bipolar half-plane map
Theorems 1.6 and 1.7 and Proposition 1.8 of arXiv:2612.18914v1.
The definitions below implement the walk, sewing, quiver and Definition 1.5.
The path distances are adapted from DLQG1, Apache-2.0.
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
-/
@[expose] public section
noncomputable section
namespace DirectedDistances
universe u v
variable {V : Type u} [Quiver.{v} V]
/-- Infimum of directed path lengths, with infinity for unreachable endpoints. -/ def sdp (a b : V) : ℕ∞ :=
  ⨅ p : Quiver.Path a b, (p.length : ℕ∞)
/-- Supremum of directed path lengths, with bottom for unreachable endpoints. -/ def ldp (a b : V) : WithBot ℕ∞ :=
  @iSup (WithBot ℕ∞) (Quiver.Path a b)
    (@WithBot.instSupSet ℕ∞ _ (@ConditionallyCompletePartialOrderSup.toSupSet ℕ∞ _))
    (fun p => (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞))
end DirectedDistances
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
namespace BipolarBusemann
/-- The two kinds of KMSW walk step. -/ inductive Step
  | east
  | face (x y : ℕ)
  deriving DecidableEq, Repr
/-- The discrete measurable structure on steps. -/ instance instMeasurableSpaceStep : MeasurableSpace Step := ⊤
/-- Weight assumptions (1.3)–(1.5), with moment exponent 2 + η. -/ structure Weights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  nonDiag : ∃ a b, a ≠ b ∧ ω a b ≠ 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤
/-- Normalizing factor for the increment law. -/
def Weights.c (W : Weights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞))⁻¹
/-- Mass of each possible step. -/ def Weights.nuMass (W : Weights) : Step → ℝ≥0∞
  | .east => W.c
  | .face x y => W.c * (W.ω y.succPNat x.succPNat : ℝ≥0∞)
/-- Single-step distribution on the discrete alphabet. -/ def Weights.nu (W : Weights) : Measure Step :=
  Measure.sum fun s => W.nuMass s • Measure.dirac s
/-- Two-sided product law of the increments. -/
def Weights.lawZ (W : Weights) : Measure (ℤ → Step) := Measure.infinitePi fun _ => W.nu
/-- Choice of longest or shortest directed distance. -/ inductive XDPKind
  | ldp
  | sdp
  deriving DecidableEq, Repr
/-- One-sided increments following time a. -/ def shiftSeq (ξ : ℤ → Step) (a : ℤ) : ℕ → Step := fun i => ξ (a + i + 1)
/-- Persistent endpoints and presence flag of an edge. -/ structure ERec where
  tail : ℕ
  head : ℕ
  missing : Bool
  deriving DecidableEq, Repr
/-- Finite sewing state with its edge array and ordered boundary lists. -/ structure KState where
  E : List ERec
  nv : ℕ
  UL : List ℕ
  UR : List ℕ
  LR : List ℕ
  LL : List ℕ
  faces : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr
/-- The initial sewing state. -/ def KState.init : KState :=
  { E := [⟨0, 1, false⟩], nv := 2, UL := [0], UR := [], LR := [0], LL := [], faces := [] }
/-- Look up an edge record in the state. -/ def KState.edge (s : KState) (e : ℕ) : ERec := s.E.getD e ⟨0, 0, false⟩
/-- Index of the active boundary edge. -/ def KState.active (s : KState) : ℕ := s.UL.getLast?.getD 0
/-- Sewing update for an east step. -/ def KState.stepEast (s : KState) : KState :=
  match s.UR with
  | e :: UR' =>
    { s with E := s.E.set e { s.edge e with missing := false }, UL := s.UL ++ [e], UR := UR' }
  | [] =>
    let e := s.E.length
    { s with E := s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩], nv := s.nv + 1,
             UL := s.UL ++ [e], LR := s.LR ++ [e] }
/-- Sewing update for a face with the given side parameters. -/ def KState.stepFace (s : KState) (x y : ℕ) : KState :=
  let k := s.UL.length
  let sU := min (k - 1) x
  let m := x - sU
  let consumed := s.UL.drop (k - 1 - sU)
  let told := (s.edge s.active).head
  let uOld := (s.edge (consumed.headD 0)).tail
  let chain : List ℕ := (List.range m).map (s.nv + ·) ++ [uOld]
  let nE := s.E.length
  let nEdges : List ℕ := (List.range m).map (nE + ·)
  let nRecs : List ERec := (List.range m).map fun i => ⟨chain.getD i 0, chain.getD (i + 1) 0, true⟩
  let sf := chain.headD 0
  let nv1 := s.nv + m
  let ls : List ℕ := [sf] ++ (List.range y).map (nv1 + ·) ++ [told]
  let lam := nE + m
  let lamRec : ERec := ⟨ls.getD 0 0, ls.getD 1 0, false⟩
  let mEdges : List ℕ := (List.range y).map (lam + 1 + ·)
  let mRecs : List ERec := (List.range y).map fun i => ⟨ls.getD (i + 1) 0, ls.getD (i + 2) 0, true⟩
  { E := s.E ++ nRecs ++ [lamRec] ++ mRecs
    nv := nv1 + y
    UL := s.UL.take (k - 1 - sU) ++ [lam]
    UR := mEdges ++ s.UR
    LR := s.LR
    LL := nEdges ++ s.LL
    faces := s.faces ++ [(nEdges ++ consumed, lam :: mEdges)] }
/-- Apply the sewing update for one increment. -/ def KState.step (s : KState) : Step → KState
  | .east => s.stepEast
  | .face x y => s.stepFace x y
/-- State after the first n increments. -/ def stageN (ζ : ℕ → Step) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stageN ζ k).step (ζ k)
/-- Tail or head of the active edge at stage k. -/ def endId (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stageN ζ k
  if σ then (s.edge s.active).head else (s.edge s.active).tail
/-- Eventual value of a partial sequence, absent if it does not stabilize to a value. -/
def evLim {α : Type*} (f : ℕ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ k in Filter.atTop, f k = some c then some h.choose else none
/-- Limiting endpoint of a specified edge. -/ def edgeEnd (ζ : ℕ → Step) (e : ℕ) (σ : Bool) : Option ℕ :=
  evLim fun k => (stageN ζ k).E[e]?.map fun r => if σ then r.head else r.tail
/-- Stabilized entry of the lower left boundary. -/
def llEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LL.reverse[m]?
/-- Vertex at a given position west of the root. -/ def westVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (llEntry ζ i).bind fun e => edgeEnd ζ e false
/-- A vertex is the tail of an active edge at some stage. -/
def HasOut (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ k, endId ζ k false = v
/-- Western boundary position with an outgoing edge. -/
def WestOut (ζ : ℕ → Step) (t : ℕ) : Prop := ∃ v, westVtx ζ t = some v ∧ HasOut ζ v
/-- Western boundary vertex of rank i, counting from the root tail. -/ def xWest (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i then westVtx ζ h.choose else none
/-- Stabilized entry of the lower right boundary. -/
def lrEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LR[m]?
/-- Vertex at a given eastern boundary position. -/ def eastVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (lrEntry ζ i).bind fun e => edgeEnd ζ e true
/-- Positive eastern boundary position with an outgoing edge. -/
def EastOut (ζ : ℕ → Step) (t : ℕ) : Prop := 1 ≤ t ∧ ∃ v, eastVtx ζ t = some v ∧ HasOut ζ v
/-- Eastern boundary vertex of rank i, starting at the root head. -/ def xEast (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, EastOut ζ t ∧ Nat.count (EastOut ζ) t = i then eastVtx ζ h.choose else none
/-- Boundary vertices with outgoing edges, in west-to-east order. -/ def xk (ζ : ℕ → Step) (k : ℤ) : Option ℕ :=
  if 0 < k then xEast ζ (k - 1).toNat else xWest ζ (-k).toNat
/-- Persistent vertex identifiers for the half-plane map. -/ def HalfPlane (_ζ : ℕ → Step) : Type := ℕ
/-- Edge selected at stage k. -/ def lamId (ζ : ℕ → Step) (k : ℕ) : ℕ := (stageN ζ k).active
/-- An edge is present if it was selected at some stage. -/
def IsActiveEdge (ζ : ℕ → Step) (e : ℕ) : Prop := ∃ k, lamId ζ k = e
/-- Arrows are present edge identifiers with specified endpoints. -/
instance instQuiverHalfPlane (ζ : ℕ → Step) : Quiver (HalfPlane ζ) where
  Hom v w := {e : ℕ // IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w}
/-- Extended distance for the chosen path convention. -/
def XDPKind.dist (X : XDPKind) {V : Type*} [Quiver V] (a b : V) : WithBot ℕ∞ :=
  match X with
  | .ldp => DirectedDistances.ldp a b
  | .sdp => ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞)
/-- Finite natural distance when it exists. -/
def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, X.dist a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) then some h.choose else none
/-- Cycle of darts on the outer face. -/ def KState.outerCycle (s : KState) : List ℕ :=
  s.UL.map (2 * ·) ++ s.UR.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1)) ++ (s.LL.reverse.map (2 * · + 1))
/-- Cycle of darts for a sewn face. -/ def KState.faceCycle (rl : List ℕ × List ℕ) : List ℕ :=
  rl.1.map (2 * ·) ++ (rl.2.reverse.map (2 * · + 1))
/-- Outer and interior face cycles. -/
def KState.cycles (s : KState) : List (List ℕ) := s.outerCycle :: s.faces.map KState.faceCycle
/-- Successor in a face cycle. -/ def KState.phi? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + 1) % c.length)).head?)
/-- Test whether the forward dart is present. -/ def KState.presentFwd (s : KState) (d : ℕ) : Bool :=
  d % 2 == 0 && (s.E[d / 2]?.map ERec.missing == some false)
/-- Predecessor in a face cycle. -/ def KState.phiInv? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + c.length - 1) % c.length)).head?)
/-- Neighbor in the rotation at a vertex. -/
def KState.leftNb (s : KState) (d : ℕ) : Option ℕ := (s.phiInv? d).map (· ^^^ 1)
/-- Test for the leftmost outgoing dart. -/ def KState.isLeftOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (decide (d ∈ s.outerCycle) ||
    match s.leftNb d with | some n => n == d || !(s.presentFwd n) | none => false)
/-- Initial vertex of an oriented dart. -/ def KState.dartVtx (s : KState) (d : ℕ) : Option ℕ :=
  (s.E[d / 2]?).map fun e => if d % 2 == 0 then e.tail else e.head
/-- Outgoing darts at a vertex. -/ def KState.outDarts (s : KState) (v : ℕ) : List ℕ :=
  (List.range (2 * s.E.length)).filter fun d => s.presentFwd d && s.dartVtx d == some v
/-- Finite-stage leftmost outgoing edge, if defined. -/ def KState.leftOut (s : KState) (v : ℕ) : Option ℕ :=
  match (s.outDarts v).filter s.isLeftOut with | [d] => some (d / 2) | _ => none
/-- Eventual leftmost outgoing edge. -/
def leftOutHalf (ζ : ℕ → Step) (v : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).leftOut v
/-- Partial vertex enumeration along the leftmost path. -/ def leftVtxHalf (ζ : ℕ → Step) (v : ℕ) : ℕ → Option ℕ
  | 0 => some v
  | k + 1 => (leftVtxHalf ζ v k).bind fun u => (leftOutHalf ζ u).bind fun e => edgeEnd ζ e true
/-- Leftmost path from the root tail. -/ def yVtx (ζ : ℕ → Step) (k : ℕ) : Option ℕ := leftVtxHalf ζ (endId ζ 0 false) k
/-- Leftmost path from boundary vertex of index −1. -/
def zVtx (ζ : ℕ → Step) (k : ℕ) : Option ℕ := (xWest ζ 1).bind fun v => leftVtxHalf ζ v k

namespace ArxivV1
variable {V : Type*} [Quiver V]
/-- Definition 1.5(1). The value `some n` of `fin?` records a finite distance. -/
def Admissible (X : XDPKind) (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in atTop,
    ∃ n : ℕ, 0 < n ∧ X.fin? (u k) (w j) = some n
/-- Definition 1.5(2), including the normalization and (1.12). -/
def IsBusemann (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible X K u w → ∀ k k' : K, ∀ᶠ j in atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧
      U k' - U k = (m : ℤ) - n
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

end ArxivV1
end BipolarBusemann

namespace BipolarBusemann.Palomar
/-- Theorem 1.6. Almost sure existence, uniqueness and a measurable version on the boundary. -/
theorem thm_1_6 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) := by sorry
/-- Theorem 1.7(i). Independence of all boundary increments. -/
theorem thm_1_7_i (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ := by sorry
/-- Theorem 1.7(ii). Identical increment laws on each side of zero separately. -/
theorem thm_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) := by sorry
/-- Theorem 1.7(iii). Almost sure increment bounds for each distance. -/
theorem thm_1_7_iii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) := by sorry
/-- Theorem 1.7(iv). Nondegeneracy at index one. -/
theorem thm_1_7_iv (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} := by sorry
/-- Proposition 1.8. Existence, uniqueness and a measurable version along the leftmost path from the root tail. -/
theorem prop_1_8_exists_y (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat) := by sorry
/-- Proposition 1.8(i). Independence of the path increments. -/
theorem prop_1_8_i (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ := by sorry
/-- Proposition 1.8(ii). Identical distributions of the path increments. -/
theorem prop_1_8_ii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ := by sorry
/-- Proposition 1.8(iii). Almost sure bounds on the path increments. -/
theorem prop_1_8_iii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) := by sorry
/-- Proposition 1.8(iv). Nondegeneracy at index one on this path. -/
theorem prop_1_8_iv (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} := by sorry
/-- Proposition 1.8(v). Independence from the boundary process restricted to nonnegative indices. -/
theorem prop_1_8_v (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by sorry
/-- Proposition 1.8. Existence, uniqueness and a measurable version along the path from boundary index −1. -/
theorem prop_1_8_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) := by sorry
/-- Proposition 1.8. Equality in law of the two entire one-sided processes. -/
theorem prop_1_8_law_z (W : Weights) (xdp : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, ArxivV1.BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ := by sorry

end BipolarBusemann.Palomar
end
end
