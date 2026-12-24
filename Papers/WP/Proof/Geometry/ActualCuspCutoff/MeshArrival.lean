import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshLog
/-! The incoming radial velocity is the negative of the opposite initial tangent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

namespace Rays

variable {g} (L : Rays g)

theorem arrival {o p : X} {r : ℝ} {v : ℂ}
    (hi : letI := g.charts; ENNReal.ofReal (dist p o) < globalInjectivityRadius g.weight)
    (hn : letI := g.charts; IsNormalRadius g.weight o r)
    (hr : dist p o < r)
    (hv : letI := g.charts; v ∈ (tangentBall g.weight o r : Set ℂ))
    (he : letI := g.charts; exponential g.weight o v = p) :
    letI := g.charts
    let i := chartIndex g.atlas p
    let F := (g.atlas.chart i) ∘ exponential g.weight o
    fderiv ℝ F v v = -L.tangent p o := by
  let _ := g.charts
  let _ := g.analytic
  intro i F
  let e := g.atlas.chart i
  obtain ⟨_, _, _, _, _, hu, _⟩ := exists_original_normal_inverse g.weight hn
  have hv' : L.tangent o p ∈ (tangentBall g.weight o r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, L.size, dist_comm]
    exact hr
  have he' : L.tangent o p = v := hu.injOn hv' hv ((L.exp_tangent o p).trans he.symm)
  have hf : e ∘ L.path p o = fun s : ℝ => F ((1 - s) • v) := by
    rw [← L.reverse hi]
    funext s
    dsimp only [F, Function.comp_apply, e]
    rw [← he', exponential_smul_eq_geodesic g.weight g.complete_geodesics (L.initial o p)]
  have hF : DifferentiableAt ℝ F v :=
    (contDiffAt_original_exponential_chart g.weight hn i hv (by
      rw [he]
      exact chartIndex_mem _ _)).differentiableAt (by simp)
  have hd : HasDerivAt (fun s : ℝ => (1 - s) • v) (-v) 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const v
  have hF' : HasFDerivAt F (fderiv ℝ F v) ((1 - (0 : ℝ)) • v) := by
    simpa only [sub_zero, one_smul] using hF.hasFDerivAt
  have hD : HasDerivAt (e ∘ L.path p o) (fderiv ℝ F v (-v)) 0 := by
    rw [hf]
    exact hF'.comp_hasDerivAt 0 hd
  have h₀ : fderiv ℝ (e ∘ L.path p o) 0 1 = L.tangent p o := (L.initial p o).2.2
  rw [hD.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    map_neg] at h₀
  exact neg_eq_iff_eq_neg.mp h₀

end Rays

end WP.V5.Spectral.PlanarCutoffs.Mesh
