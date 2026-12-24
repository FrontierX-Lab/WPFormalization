import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshHessian
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshConstruct
/-! Construct the required frame from the original smooth atlas, curvature and radius. -/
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

def vector (x y : X) : ℂ :=
  letI := g.charts
  Real.sqrt (pointWeight g.weight x) • L.tangent x y

theorem size_vector (x y : X) : ‖L.vector x y‖ = dist x y := by
  let _ := g.charts
  unfold vector
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact L.size x y

theorem dot_vector (x y o : X) :
    letI := g.charts
    ⟪L.vector x y, L.vector x o⟫_ℝ =
      pointWeight g.weight x * ⟪L.tangent x y, L.tangent x o⟫_ℝ := by
  let _ := g.charts
  unfold vector
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.sq_sqrt (pointWeight_pos _ _).le]

theorem onto_vector {r : ℝ} (x : X) (v : ℂ)
    (hi : letI := g.charts; ENNReal.ofReal r ≤ globalInjectivityRadius g.weight)
    (hv : ‖v‖ < r) : ∃ y, L.vector x y = v := by
  let _ := g.charts
  let s := Real.sqrt (pointWeight g.weight x)
  have hs : 0 < s := Real.sqrt_pos.mpr (pointWeight_pos _ _)
  have h : s * ‖s⁻¹ • v‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
    exact hv
  refine ⟨exponential g.weight x (s⁻¹ • v), ?_⟩
  change s • L.tangent x _ = v
  rw [L.tangent_exp x _ hi h, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

theorem hinge (x y o : X) {K ε η : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (hκ : letI := g.charts; ∀ p : X, |gaussianCurvature g.weight p| ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight)
    (hdist : dist x y + dist x o < ε)
    (hsmall : K * (dist x y + dist x o) ^ 2 ≤ η / 32) :
    |dist y o ^ 2 - ‖L.vector x o - L.vector x y‖ ^ 2| ≤ η * dist x y ^ 2 := by
  let _ := g.charts
  let f (r : ℝ) := dist (L.path x y r) o ^ 2
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      |deriv (deriv f) t - 2 * dist x y ^ 2| ≤ η * dist x y ^ 2 ∧
      (t = 0 → deriv f t =
        -(2 * pointWeight g.weight x * ⟪L.tangent x y, L.tangent x o⟫_ℝ)) := by
    have hd : dist (L.path x y t) o ≤ dist x y + dist x o := by
      apply (dist_triangle _ x _).trans
      have hu := (L.shortest x y).2.2.2 t ht 0 (by simp)
      rw [L.first, sub_zero, abs_of_nonneg ht.1] at hu
      rw [hu]
      exact add_le_add (mul_le_of_le_one_right dist_nonneg ht.2) le_rfl
    exact L.distance_variation x y o hK hε hη hη' hκ hi (hd.trans_lt hdist)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) hK.le).trans hsmall)
  have hb := quadratic_error (f := f) (sq_nonneg (dist x y)) hη.le
    (fun t ht => ⟨(ha t ht).1, (ha t ht).2.1, (ha t ht).2.2.1⟩)
  have hc : f 1 = dist y o ^ 2 := by simp [f, L.last]
  have hd : f 0 = dist x o ^ 2 := by simp [f, L.first]
  rw [hc, hd, (ha 0 (by simp)).2.2.2 rfl] at hb
  rw [norm_sub_sq_real, L.size_vector, L.size_vector, real_inner_comm, L.dot_vector]
  convert hb using 2
  ring
end Rays

end WP.V5.Spectral.PlanarCutoffs.Mesh
