module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneDictBeta
public import BipolarBusemann.Internal.Section4.BR2QAe

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust

theorem bh_beta_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (i : ℕ),
    lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W] with ξ hO hV hP h213 hG n i
  have hA := pAcyclic_of_paths ξ hP.2.2
  exact lamId_mem_betaEdgesHalf_iff hO hV hA (h213 n) (hG n) i

end BipolarBusemann.Internal.Section4

end
