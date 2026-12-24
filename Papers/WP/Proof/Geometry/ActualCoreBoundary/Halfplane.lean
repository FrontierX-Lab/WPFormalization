import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

/-- A genuine complete geodesic contained in a closed halfplane can touch
its bounding geodesic only by coinciding with it. The proof uses the actual
SL fractional-linear coefficients and finite points on either side. -/
theorem axis_zero_of_one_sided (M : SL(2, ℝ))
    (hside : ∀ u : ℝ, 0 ≤ (M • axis u).re)
    (s : ℝ) (hs : (M • axis s).re = 0) :
    ∀ u : ℝ, (M • axis u).re = 0 := by
  let A : ℝ := M 0 0 * M 1 0
  let B : ℝ := M 0 1 * M 1 1
  have hpoly (u : ℝ) : 0 ≤ A * Real.exp u ^ 2 + B := by
    have h := div_nonneg (hside u) (M • axis u).im_pos.le
    rw [WP.Geometry.HyperbolicCollar.smul_axis_re_div_im] at h
    have hh := mul_nonneg h (Real.exp_pos u).le
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), pow_two,
      mul_assoc, A, B] using hh
  have hzero : A * Real.exp s ^ 2 + B = 0 := by
    have h : M 0 0 * M 1 0 * Real.exp s + M 0 1 * M 1 1 / Real.exp s = 0 := by
      rw [← WP.Geometry.HyperbolicCollar.smul_axis_re_div_im, hs, zero_div]
    have hh := congrArg (fun x : ℝ => x * Real.exp s) h
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul,
      pow_two, mul_assoc, A, B] using hh
  have hp := hpoly (s + Real.log 2)
  have hm := hpoly (s - Real.log 2)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hp
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hm
  have hAX : A * Real.exp s ^ 2 = 0 := by nlinarith only [hzero, hp, hm]
  have hA : A = 0 := (mul_eq_zero.mp hAX).resolve_right (pow_ne_zero _ (Real.exp_ne_zero s))
  have hB : B = 0 := by simpa only [hA, zero_mul, zero_add] using hzero
  intro u
  rw [WP.Geometry.HyperbolicCollar.smul_axis_re]
  change (A * Real.exp u ^ 2 + B) / _ = 0
  rw [hA, hB, zero_mul, zero_add, zero_div]

theorem conjugateAxis_subset_of_one_sided (P Q : SL(2, ℝ))
    (hside : ∀ u : ℝ, 0 ≤ (Q⁻¹ • conjugateAxis P u).re)
    (s : ℝ) (hs : conjugateAxis P s ∈ range (conjugateAxis Q)) :
    range (conjugateAxis P) ⊆ range (conjugateAxis Q) := by
  let M := Q⁻¹ * P
  have hzero : (M • axis s).re = 0 := by
    obtain ⟨t, ht⟩ := hs
    have he := congrArg (fun x : ℍ => Q⁻¹ • x) ht
    have hMs : M • axis s = axis t := by
      simpa only [M, conjugateAxis, mul_smul, inv_smul_smul] using he.symm
    rw [hMs, axis_re]
  have hsideM : ∀ u : ℝ, 0 ≤ (M • axis u).re := by
    intro u
    simpa only [M, conjugateAxis, mul_smul] using hside u
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, ht⟩ := WP.Geometry.HyperbolicCollar.mem_range_axis_iff (M • axis u) |>.mpr
    (axis_zero_of_one_sided M hsideM s hzero u)
  refine ⟨t, ?_⟩
  simpa only [M, conjugateAxis, mul_smul, smul_inv_smul] using congrArg (fun x : ℍ => Q • x) ht

end WP.V5.Stage1.CoreBoundary
