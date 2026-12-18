module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18QLaw
public import BipolarBusemann.Internal.Section4.Prop18QCore
public import BipolarBusemann.Internal.Section4.GeoAe
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant

theorem ae_qmEta_psi (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ n' : ℕ,
    tauK (shiftSeq (Transport.Psi ξ) 0) 1 = some n' → QmEta X (Transport.Psi ξ) n' := by
  have h : ∀ᵐ η ∂(W.lawZ.map Transport.Psi), ∀ n' : ℕ,
      tauK (shiftSeq η 0) 1 = some n' → QmEta X η n' := by
    rw [Transport.coup_law]; exact ae_qmEta W.dual X
  exact ae_of_ae_map (Transport.aemeasurable_Psi W) h

/-- **The coupling identity, almost surely.** -/
theorem qm_bus_ae (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ∀ j : ℕ,
    bdPhi X (Zhat (shiftSeq ξ (tau1Z ξ))) j =
      busLim X (shiftSeq (Transport.Psi ξ) 0) ((j : ℤ) + 1) -
        busLim X (shiftSeq (Transport.Psi ξ) 0) 1 := by
  filter_upwards [cmpCtx_ae W, ae_hatCtx W, ae_hat_hasOut W, ae_tauK_isSome W, ae_mirrorPlaneIso W,
    ae_planeReg W, ae_planeReg_psi W, ae_tauK_one_psi W, ae_qmEta_psi W X] with ξ hcmp hH hout htau
    hI hRξ hRη hτ' hEη j
  obtain ⟨n, hn⟩ := htau 1
  obtain ⟨I⟩ := hI
  have hτ : (tauK (shiftSeq ξ 0) 1).isSome := by rw [hn]; rfl
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hτ'
  obtain ⟨hr1, hr2⟩ := geo_root hRξ.osc hRη.osc I hτ hτ'
  have hgeo := geo_quad hRξ hRη I hτ hτ'
  rw [tau1Z_of_tauK hn] at hgeo hr1
  rw [tau1Z_of_tauK hn'] at hgeo hr2
  rw [tau1Z_of_tauK hn]
  exact qm_bus_det X I (hcmp 1 n hn) (hH 1 n hn) (hout 1 n hn) (hEη n' hn') hgeo hr1 hr2 j

/-- Almost surely, `Y` is the quadrant functional `bdPhi` of `Ẑ(shiftSeq ξ 0)`. -/
theorem ae_Y_eq_bdPhi (W : Weights) (X : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, Y ξ = bdPhi X (Zhat (shiftSeq ξ 0)) := by
  filter_upwards [hBY, ae_y_vtx W, ae_lb_y W] with ξ hB hyv hlb
  choose a ha hy1 hy2 using hlb
  funext k
  have := bd_busemann_eq_phi hyv.1 X a ha hy1 (fun k => yVtx (shiftSeq ξ 0) k.toNat)
    (fun k => hy2 k.toNat) _ hB k
  simpa using this

end BipolarBusemann.Internal.Section4

end
