import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneIntegral

/-! Uniform first derivative estimates for the time-one radial integral. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

private theorem sinh_le_linear {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let f := fun t : ℝ => t * Real.cosh t - Real.sinh t
  have h : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * Real.sinh t)
      (convex_Ici _) (by unfold f; fun_prop) ?_ ?_
    · intro s _
      have h := ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
      convert h.hasDerivWithinAt using 1
      ring
    · intro s hs
      have h : 0 ≤ s := interior_subset hs
      exact mul_nonneg h (Real.sinh_nonneg_iff.mpr h)
  have h1 := h (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) (show t ∈ Ici 0 from ht) ht
  simpa [f] using h1

private theorem sinh_remainder {t : ℝ} (ht : 0 ≤ t) :
    t * Real.cosh t - Real.sinh t ≤ Real.sinh t ^ 3 := by
  have hs := Real.sinh_nonneg_iff.mpr ht
  have h : Real.cosh t ≤ Real.cosh t ^ 2 := le_self_pow₀ (Real.one_le_cosh t) (by decide)
  have hc := mul_le_mul (Real.self_le_sinh_iff.mpr ht) h (Real.cosh_pos _).le hs
  rw [Real.cosh_sq] at hc
  linarith only [hc]

theorem integrand_derivative {x : ℝ} (hx : 1 < x) :
    let t := Real.arcosh x
    let s := Real.sinh t
    let e := Real.exp (-t ^ 2 / 4)
    HasDerivAt integrand (-(e * ((t * Real.cosh t - s) / s ^ 3 + (t / s) ^ 2 / 2))) x := by
  intro t s e
  have hp := Real.arcosh_pos hx
  have hs := Real.sinh_pos_iff.mpr hp
  have h : HasDerivAt Real.arcosh (Real.sinh (Real.arcosh x))⁻¹ x := by
    rw [Real.sinh_arcosh hx.le]
    exact Real.hasDerivAt_arcosh hx
  have hr := h.div h.sinh hs.ne'
  have hg := (((h.pow 2).neg).div_const 4).exp
  convert hr.mul hg using 1
  · rfl
  simp only [s, e, t, Pi.neg_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem derivative_bound {x : ℝ} (hx : 1 < x) :
    ‖deriv integrand x‖ ≤ 2 * Real.exp (-(Real.arcosh x) ^ 2 / 4) := by
  let t := Real.arcosh x
  have ht := Real.arcosh_pos hx
  have hs := Real.sinh_pos_iff.mpr ht
  have h0 := sub_nonneg.mpr (sinh_le_linear ht.le)
  have h1 := div_le_one_of_le₀ (sinh_remainder ht.le) (pow_nonneg hs.le _)
  have h2 := div_le_one_of_le₀ (Real.self_le_sinh_iff.mpr ht.le) hs.le
  have h3 := pow_le_one₀ (div_nonneg ht.le hs.le) h2 (n := 2)
  rw [(integrand_derivative hx).deriv, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [h1,h3]

theorem integrand_radial_derivative {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    HasDerivAt (fun t => integrand (Real.cosh t + w ^ 2))
      (deriv integrand (Real.cosh r + w ^ 2) * Real.sinh r) r ∧
    ‖deriv integrand (Real.cosh r + w ^ 2) * Real.sinh r‖ ≤
      2 * Real.exp 81 * (Real.cosh r ^ 7)⁻¹ * (1 + w ^ 2)⁻¹ := by
  have hx : 1 < Real.cosh r + w ^ 2 :=
    (Real.one_le_cosh _).trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos hw))
  have hs := Real.sinh_nonneg_iff.mpr hr
  have hsc : Real.sinh r ≤ Real.cosh r := by
    have := Real.cosh_sub_sinh r
    linarith only [this,Real.exp_pos (-r)]
  have hh : DifferentiableAt ℝ integrand (Real.cosh r + w ^ 2) :=
    (integrand_derivative hx).differentiableAt
  have hc := hh.hasDerivAt.comp r ((Real.hasDerivAt_cosh r).add_const (w ^ 2))
  refine ⟨hc,?_⟩
  rw [norm_mul, Real.norm_eq_abs (Real.sinh _), abs_of_nonneg hs]
  apply (mul_le_mul ((derivative_bound hx).trans
    (mul_le_mul_of_nonneg_left (factored_bound (Real.one_le_cosh r) w)
      (by norm_num : (0 : ℝ) ≤ 2))) hsc hs (by positivity)).trans_eq
  have := Real.cosh_pos r
  field_simp

end WP.V5.Spectral.PlanarCutoffs.TimeOne
