import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedCuspStepLimit
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedBoundaryProfileLimit
import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolumeTarget

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof Filter Finset
open scoped Topology

theorem carrier_boundary_profile_product (z ell:ℕ)(x:Fin ell→ℝ) :
    (∏i:Fin (z+ell),boundaryFactor 0 (carrierBoundaryLengths z x i))=
      ∏i:Fin ell,boundaryFactor 0 (x i) := by
  have hz : boundaryFactor 0 0=1 := by simpa using (boundary_factor_endpoints 0).1
  rw [Fin.prod_univ_add]
  simp only [carrierBoundaryLengths,Fin.append_left,Fin.append_right,hz,prod_const_one,one_mul]

/-- The actual local H0=0,delta=1 scaled boundary ratio, before any inverse
limit coefficient is taken. All cusp and boundary volumes use the same G. -/
theorem local_leading_ratio_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (z ell:ℕ)(hm:1 ≤ z+ell)(x:Fin ell→ℝ)(hx:∀i,0 ≤ x i) :
    Tendsto (fun g:ℕ=>(8*Real.pi^2)*(g:ℝ)*
      localShiftedRatio G (z+ell+1) 0 z ell x g)
      atTop (𝓝 (∏i:Fin ell,boundaryFactor 0 (x i))) := by
  have hL : ∀i,0 ≤ carrierBoundaryLengths z x i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j;simpa only [carrierBoundaryLengths,Fin.append_left] using (show (0:ℝ) ≤ 0 from le_rfl)
    · intro j;simpa only [carrierBoundaryLengths,Fin.append_right] using hx j
  have hb := fixed_boundary_profile_tendsto G (z+ell) hm (carrierBoundaryLengths z x) hL
  rw [carrier_boundary_profile_product] at hb
  have hh := (fixed_inverse_cusp_step_tendsto G (z+ell)).mul hb
  simp only [one_mul] at hh
  have hnz := (fixed_cusp_step_tendsto G (z+ell)).eventually_ne (by norm_num : (1:ℝ)≠0)
  apply hh.congr'
  filter_upwards [hnz] with g hg
  have hv : cuspVolume G g (z+ell)≠0 :=
    (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hg).2).2
  unfold localShiftedRatio
  simp only [Nat.sub_zero]
  rw [div_mul_div_comm]
  calc
    _ = ((8*Real.pi^2*(g:ℝ))*wpVolume G g (z+ell) (carrierBoundaryLengths z x))*
        cuspVolume G g (z+ell)/(cuspVolume G g (z+ell+1)*cuspVolume G g (z+ell)) := by ring
    _ = (8*Real.pi^2*(g:ℝ))*wpVolume G g (z+ell) (carrierBoundaryLengths z x)/
        cuspVolume G g (z+ell+1) := mul_div_mul_right _ _ hv
    _ = _ := by ring

end WP.V5.Spectral.LeadingPantsVolumeProof
