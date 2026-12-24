import Papers.WP.Proof.Volumes.GrowingBoundaryLimit
import Papers.WP.Proof.Analysis.BoundaryFactorBasic

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External Filter Finset
open scoped Topology

/-- The actual fixed-boundary quotient tends to the product of the actual
zero-density boundary profiles. The physical length vector stays literal. -/
theorem fixed_boundary_profile_tendsto {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (m:ℕ)(hm:1 ≤ m)(L:Fin m→ℝ)(hL:∀i,0 ≤ L i) :
    Tendsto (fun g:ℕ=>wpVolume G g m L/cuspVolume G g m)
      atTop (𝓝 (∏i,boundaryFactor 0 (L i))) := by
  have hl (i:Fin m) : Tendsto (fun g:ℕ=>L i/Real.sqrt (g:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (L i)
  have h := fixed_cusp_growing_boundary_limit P G m hm (fun _=>L) (fun _=>hL) hl
  have hp : (∏i,boundaryFactor 0 (L i))≠0 :=
    (prod_pos (fun i _=>boundaryFactor_pos _ _)).ne'
  have hh := h.mul_const (∏i,boundaryFactor 0 (L i))
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [] with g
  rw [←div_div,div_mul_cancel₀ _ hp]

end WP.V5.Spectral.LeadingPantsVolumeProof
