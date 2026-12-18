module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_init
public import BipolarBusemann.Frozen.KMSW.KState_step
public import BipolarBusemann.Frozen.KMSW.ERec
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.KMSW.KState_active
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.KMSW.KState_leftOut

/-! These definitions are grouped so that Lean shares the same pattern-matching
helpers here and in the single-file statement module. -/
@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann

def stageN (ζ : ℕ → Step) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stageN ζ k).step (ζ k)

def endId (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stageN ζ k
  if σ then (s.edge s.active).head else (s.edge s.active).tail

def edgeEnd (ζ : ℕ → Step) (e : ℕ) (σ : Bool) : Option ℕ :=
  evLim fun k => (stageN ζ k).E[e]?.map fun r => if σ then r.head else r.tail

def llEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LL.reverse[m]?

def westVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (llEntry ζ i).bind fun e => edgeEnd ζ e false

def lrEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LR[m]?

def eastVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some (endId ζ 0 false)
  | i + 1 => (lrEntry ζ i).bind fun e => edgeEnd ζ e true

def leftOutHalf (ζ : ℕ → Step) (v : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).leftOut v

def leftVtxHalf (ζ : ℕ → Step) (v : ℕ) : ℕ → Option ℕ
  | 0 => some v
  | k + 1 => (leftVtxHalf ζ v k).bind fun u => (leftOutHalf ζ u).bind fun e => edgeEnd ζ e true

end BipolarBusemann
end
end
