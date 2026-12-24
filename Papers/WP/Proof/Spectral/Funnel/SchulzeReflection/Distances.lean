import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.SourceFamily

/-! The distance of the actual two nonincident mirrors is s/2. The lower
bound uses the actual displacement infimum; the upper bound is attained
by two explicitly constructed points of the SAME fixed loci. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open WP.V5.Task2.CriticalMoving Set
open scoped MatrixGroups UpperHalfPlane

theorem mirror_distance_lower (s : ℝ) (hs : 0 < s) (u v : ℍ)
    (hu : mirror1 s • u = u) (hv : mirror2 • v = v) : s / 2 ≤ dist u v := by
  let g := parabolicA 2 * parabolicB (lowerParameter s)
  have hdisp : s ≤ dist u (g • u) := by
    rw [← third_generator_physical_length s hs]
    exact csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩ ⟨u, rfl⟩
  have hact : g • u = mirror2 • u := by
    rw [← gl_SL_action, ← source_gamma3, mul_smul, hu]
  have hd := mirror2_isometry.dist_eq v u
  rw [hv] at hd
  have ht := dist_triangle u v (mirror2 • u)
  rw [hact] at hdisp
  rw [hd, dist_comm v u] at ht
  linarith

private theorem rational_cosh (q r : ℝ) (hq : q ≠ 0) (h1 : 1 - q ≠ 0)
    (hr : r ≠ 0) (hsq : r ^ 2 = 1 - 2 * q) :
    ((q / (1 - q) - 1) ^ 2 + (q * r / (1 - q)) ^ 2 + r ^ 2) /
      (2 * (q * r / (1 - q)) * r) = (1 - q) / q := by
  field_simp
  nlinarith [sq_nonneg q, congrArg (fun x : ℝ => x * q ^ 2) hsq,
    congrArg (fun x : ℝ => x * q) hsq]

theorem lowerParameter_eq_cosh_add_one (s : ℝ) :
    lowerParameter s = Real.cosh (s / 2) + 1 := by
  have hd := Real.cosh_two_mul (s / 4)
  have hi := Real.cosh_sq_sub_sinh_sq (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at hd
  unfold lowerParameter rho
  nlinarith

/-- Actual points attain the lower distance bound; no generic surface
distance, assigned waist or unseen mirror-separation premise is supplied. -/
theorem mirror_distance_attained (s : ℝ) (hs : 0 < s) :
    ∃ u v : ℍ, mirror1 s • u = u ∧ mirror2 • v = v ∧ dist u v = s / 2 := by
  let q := radius s
  have hq : 0 < q := radius_pos s
  have hqh : q < 1 / 2 := radius_lt_half s hs
  have h1 : 0 < 1 - q := by linarith
  let r := Real.sqrt (1 - 2 * q)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r ^ 2 = 1 - 2 * q := Real.sq_sqrt (by linarith)
  let u : ℍ := ⟨⟨q / (1 - q), q * r / (1 - q)⟩, div_pos (mul_pos hq hr) h1⟩
  let v : ℍ := ⟨⟨1, r⟩, hr⟩
  refine ⟨u, v, ?_, ?_, ?_⟩
  · rw [mirror1_fixed_circle]
    change (q / (1 - q) - q) ^ 2 + (q * r / (1 - q)) ^ 2 = q ^ 2
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * q ^ 2) hrsq]
  · exact (mirror2_fixed v).2 rfl
  · apply Real.cosh_injOn dist_nonneg (by change 0 ≤ s / 2; linarith)
    rw [UpperHalfPlane.cosh_dist']
    change ((q / (1 - q) - 1) ^ 2 + (q * r / (1 - q)) ^ 2 + r ^ 2) /
      (2 * (q * r / (1 - q)) * r) = Real.cosh (s / 2)
    rw [rational_cosh q r (ne_of_gt hq) (ne_of_gt h1) (ne_of_gt hr) hrsq]
    have hb := lowerParameter_mul_radius s
    have hc := lowerParameter_eq_cosh_add_one s
    apply (div_eq_iff (ne_of_gt hq)).2
    change 1 - radius s = Real.cosh (s / 2) * radius s
    rw [hc] at hb
    nlinarith

end WP.V5.Spectral.SchulzeReflection
