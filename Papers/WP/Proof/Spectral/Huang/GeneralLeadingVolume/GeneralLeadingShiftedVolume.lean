import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.LeadingHandleChains
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LeadingShiftedVolume

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.LeadingPantsVolumeProof Filter Finset
open scoped Topology

/-- Leading actual delta1 ratio for EVERY fixed genus loss H, with the true
Euler relation and the original scaling genus g+H. This is a limit theorem,
not a new coefficient property field. -/
theorem general_delta_one_ratio_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n H z ell:ℕ)(hp:1 ≤ z+ell)(hdim:z+ell+1=n+2*H)
    (x:Fin ell→ℝ)(hx:∀i,0 ≤ x i) :
    Tendsto (fun g:ℕ=>(8*Real.pi^2)*((g+H:ℕ):ℝ)*
      localShiftedRatio G n H z ell x (g+H))
      atTop (𝓝 (∏i:Fin ell,boundaryFactor 0 (x i))) := by
  have hL : ∀i,0 ≤ carrierBoundaryLengths z x i := by
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [carrierBoundaryLengths,Fin.append_left] using (le_refl (0:ℝ))
    · simpa only [carrierBoundaryLengths,Fin.append_right] using hx j
  have hb := fixed_boundary_profile_tendsto G (z+ell) hp (carrierBoundaryLengths z x) hL
  rw [carrier_boundary_profile_product] at hb
  have ht:=(((fixed_inverse_cusp_step_tendsto G (z+ell)).mul
    (actual_handle_chain_tendsto G H n)).mul hb).mul (shifted_genus_scale_tendsto H)
  simp only [one_mul,mul_one] at ht
  have hlarge : ∀ᶠg:ℕ in atTop,cuspVolume G (g+H) n≠0 :=
    (tendsto_add_atTop_nat H).eventually (cusp_volume_eventually_ne_zero G n)
  apply ht.congr'
  filter_upwards [cusp_volume_eventually_ne_zero G (z+ell),
    cusp_volume_eventually_ne_zero G (z+ell+1),hlarge,eventually_ge_atTop 1] with g hp0 hp1 hbig hg
  have hg0:(g:ℝ)≠0 := by exact_mod_cast (by omega:g≠0)
  unfold localShiftedRatio
  rw [Nat.add_sub_cancel,←hdim]
  field_simp [hg0,hp0,hp1,hbig]

end WP.V5.Spectral.GeneralLeadingVolumeProof
