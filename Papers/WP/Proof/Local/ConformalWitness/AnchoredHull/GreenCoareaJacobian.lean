import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenRegularCoordinates
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange

/-! The exact physical coarea Jacobian in an original regular Green chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem pair_linear_det (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    D.det = (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(D (1,0)).1, (D (0,1)).1; (D (1,0)).2, (D (0,1)).2]
  let E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) M).toContinuousLinearMap
  have hE1 : E (1, 0) = D (1, 0) := by
    ext <;> simp [E, M, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hE2 : E (0, 1) = D (0, 1) := by
    ext <;> simp [E, M, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hEq : D = E := by
    apply ContinuousLinearMap.ext
    intro q
    have hq : q = q.1 • ((1,0) : ℝ × ℝ) + q.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
    calc
      D q = q.1 • D (1, 0) + q.2 • D (0, 1) := by
        conv_lhs => rw [hq]
        rw [map_add, map_smul, map_smul]
      _ = q.1 • E (1, 0) + q.2 • E (0, 1) := by rw [hE1, hE2]
      _ = E q := by
        conv_rhs => rw [hq]
        rw [map_add, map_smul, map_smul]
  rw [hEq]
  simp [E, M, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

/-- The vertical coordinate vector has Euclidean length equal to the area
Jacobian times the differential magnitude of the first coordinate. -/
theorem regular_coarea_linear_identity (L : ℂ →L[ℝ] ℝ)
    (V : (ℝ × ℝ) →L[ℝ] ℂ)
    (h : L.comp V = ContinuousLinearMap.fst ℝ ℝ ℝ) :
    ‖V (0, 1)‖ =
      |((Complex.reCLM.prod Complex.imCLM).comp V).det| *
        Real.sqrt ((L 1)^2 + (L Complex.I)^2) := by
  let A := L 1
  let B := L Complex.I
  let a := (V (1,0)).re
  let b := (V (0,1)).re
  let c := (V (1,0)).im
  let d := (V (0,1)).im
  let D := (Complex.reCLM.prod Complex.imCLM).comp V
  have hL (z : ℂ) : L z = z.re * A + z.im * B := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]
      exact (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul, A, B]
  have hA : a * A + c * B = 1 := by
    have h₁ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) h
    change L (V (1,0)) = 1 at h₁
    simpa only [hL, a, c] using h₁
  have hB : b * A + d * B = 0 := by
    have h₁ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) h
    change L (V (0,1)) = 0 at h₁
    simpa only [hL, b, d] using h₁
  have hDet : D.det = a * d - b * c := pair_linear_det D
  have hb : b = -B * D.det := by
    rw [hDet]
    linear_combination (-b) * hA + a * hB
  have hd : d = A * D.det := by
    rw [hDet]
    linear_combination (-d) * hA + c * hB
  change ‖V (0, 1)‖ = |D.det| * Real.sqrt (A ^ 2 + B ^ 2)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), Complex.sq_norm]
  rw [Complex.normSq_apply]
  change b * b + d * d = D.det ^ 2 * (A ^ 2 + B ^ 2)
  rw [hb,hd]
  ring

/-- Multiplying the actual area Jacobian by the actual hyperbolic Green
gradient gives the physical vertical arc speed on the same regular chart. -/
theorem actual_green_coarea_jacobian
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U \ {o})
    (V : (ℝ × ℝ) →L[ℝ] ℂ)
    (hV : (fderiv ℝ (realComplexLift Γ u) (z : ℂ)).comp V =
      ContinuousLinearMap.fst ℝ ℝ ℝ) :
    |((Complex.reCLM.prod Complex.imCLM).comp V).det| / z.im ^ 2 *
      greenGradientNorm Γ U o u hHarmonic (OrbitSurface.projection Γ z) =
      ‖V (0,1)‖ / z.im := by
  rw [greenGradientNorm_projection Γ U o u hHarmonic z hz]
  rw [regular_coarea_linear_identity _ V hV]
  unfold complexGradientDensity
  rw [Real.sqrt_mul (sq_nonneg z.im), Real.sqrt_sq_eq_abs, abs_of_pos z.im_pos]
  field_simp

end WP.V5.Local.ConformalWitness.AnchoredHull
