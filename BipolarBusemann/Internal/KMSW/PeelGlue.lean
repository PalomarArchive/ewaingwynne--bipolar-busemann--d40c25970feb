module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelGlueFace
public import BipolarBusemann.Internal.KMSW.PeelIso
public import BipolarBusemann.Internal.KMSW.GlueStep

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

/-- **`peel ∘ glue = id`** for every marked map of the class `Q`. -/
theorem peel_glue_of_isQ {M' : QMap D} (hM : M'.IsQ) (t : Step) (ht : M'.Adm t) :
    (peel (glue M' hM.noMissing t)).step = t ∧
      Nonempty (QIso (peel (glue M' hM.noMissing t)).map M') := by
  apply peel_glue_of_shape hM ht
  cases t with
  | east =>
    by_cases hU : M'.UR = []
    · exact plan_glue_east_b hM hU
    · obtain ⟨u, R, hUR⟩ := List.exists_cons_of_ne_nil hU
      exact plan_glue_east_a hM hUR
  | face x y => exact plan_glue_face hM ht

end QMap

namespace KState

theorem peel_glue {w : List Step} {D : Type u} [Fintype D] [DecidableEq D] {M' : QMap D}
    (I : QMap.QIso (kmapQ (runSteps w) (good_runSteps w)) M') (hS : M'.IsStd) (t : Step) (ht : M'.Adm t) :
    (QMap.peel (QMap.glue M' hS.1 t)).step = t ∧ Nonempty (QMap.QIso (QMap.peel (QMap.glue M' hS.1 t)).map M') :=
  QMap.peel_glue_of_isQ (I.isQ hS (isQ_kmapQ_runSteps w)) t ht

/-- **`peel_kmapQ_step`** (deliverable 5): peeling the marked map of the stage `s.step t` (`s = runSteps w`
reachable, `t` admissible) returns the step `t` and (a map isomorphic to) the marked map of `s`. -/
theorem peel_kmapQ_step (w : List Step) (t : Step)
    (ht : (kmapQ (runSteps w) (good_runSteps w)).Adm t) :
    (QMap.peel (kmapQ ((runSteps w).step t) ((good_runSteps w).step t))).step = t ∧
      Nonempty (QMap.QIso (QMap.peel (kmapQ ((runSteps w).step t) ((good_runSteps w).step t))).map
        (kmapQ (runSteps w) (good_runSteps w))) := by
  have hM := isQ_kmapQ_runSteps w
  obtain ⟨J⟩ := kmapQ_step (good_runSteps w) t ht
  obtain ⟨h1, ⟨K⟩⟩ := QMap.peel_iso J (kmapQ_noMissing _) (fun _ hd => hd)
  obtain ⟨h2, ⟨L⟩⟩ := QMap.peel_glue_of_isQ hM t ht
  exact ⟨h1.trans h2, ⟨K.trans L⟩⟩

end KState

end BipolarBusemann

end
