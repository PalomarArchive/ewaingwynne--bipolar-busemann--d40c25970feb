/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_cycles
public import BipolarBusemann.Frozen.KMSW.KState_presentFwd

/-! # Face permutations and the leftmost outgoing dart

These operations share the proof of lawful equality used for list membership.
Keeping them in one module gives Lean the same proof sharing as in the Challenge.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

/-- Successor in the face cycle containing the dart. -/
def KState.phi? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + 1) % c.length)).head?)

/-- Predecessor in the face cycle containing the dart. -/
def KState.phiInv? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + c.length - 1) % c.length)).head?)

/-- Neighbor immediately to the left in the rotation at a vertex. -/
def KState.leftNb (s : KState) (d : ℕ) : Option ℕ := (s.phiInv? d).map (· ^^^ 1)

/-- Test whether a present dart is the leftmost outgoing dart at its vertex. -/
def KState.isLeftOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (decide (d ∈ s.outerCycle) ||
    match s.leftNb d with | some n => n == d || !(s.presentFwd n) | none => false)

end BipolarBusemann

end

end
