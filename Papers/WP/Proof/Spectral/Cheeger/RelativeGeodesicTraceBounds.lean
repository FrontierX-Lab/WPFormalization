import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAreaPrimitive
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The trace integral on a Fermi path, its parallel-circle value, and the
effect of signed trace contributions on the smaller side of a cut. -/

noncomputable section
set_option autoImplicit false

open WP.V5.Stage1.FermiCollar
open scoped BigOperators UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

private theorem fermiPlaneFDeriv_eq_velocity (ell r θ a b : ℝ) :
    fermiPlaneFDeriv ell (r, θ) (a, b) = fermiVelocity r (ell * θ) a (ell * b) := by
  apply Prod.ext <;>
    simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap, fermiRadialVector,
      fermiAngularVector, fermiVelocity] <;> ring

/-- The actual path derivative after taking the Fermi chart into the upper
half-plane is the radial/angular velocity with period one. -/
theorem deriv_fermiPlane_path (ell : ℝ) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    deriv (fun t => fermiPlane ell (r t, θ t)) t =
      fermiVelocity (r t) (ell * θ t) (deriv r t) (ell * deriv θ t) := by
  change deriv (fermiPlane ell ∘ fun s => (r s, θ s)) t = _
  rw [((hasFDerivAt_fermiPlane ell (r t, θ t)).comp_hasDerivAt t
    (hr.hasDerivAt.prodMk hθ.hasDerivAt)).deriv, fermiPlaneFDeriv_eq_velocity]

/-- The primitive integral is bounded by the integral of the physical
speed of the very same path in the actual Fermi chart. -/
theorem abs_fermi_path_trace_le_length {a b : ℝ} (hab : a ≤ b) (ell : ℝ)
    {r θ : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hθ : ContDiff ℝ 1 θ) :
    |∫ t in a..b, fermiPrimitiveCoefficient ell (r t) * deriv θ t| ≤
      ∫ t in a..b, Real.sqrt (poincareTangentNormSq (fermiPoint (r t) (ell * θ t))
        (deriv (fun t => fermiPlane ell (r t, θ t)) t)) := by
  have hmetric (t : ℝ) : poincareTangentNormSq (fermiPoint (r t) (ell * θ t))
      (deriv (fun t => fermiPlane ell (r t, θ t)) t) =
      deriv r t ^ 2 + (ell * Real.cosh (r t)) ^ 2 * deriv θ t ^ 2 := by
    rw [deriv_fermiPlane_path ell (hr.differentiable one_ne_zero t)
      (hθ.differentiable one_ne_zero t), fermiVelocity_metric_period_one]
  have hpair : Continuous (fun t => fermiPrimitiveCoefficient ell (r t) * deriv θ t) := by
    unfold fermiPrimitiveCoefficient
    exact (continuous_const.mul (Real.continuous_sinh.comp hr.continuous)).mul
      hθ.continuous_deriv_one
  simp_rw [hmetric]
  apply abs_traceIntegral_le_length hab hpair
  · exact Real.continuous_sqrt.comp ((hr.continuous_deriv_one.pow 2).add
      ((continuous_const.mul (Real.continuous_cosh.comp hr.continuous)).pow 2 |>.mul
        (hθ.continuous_deriv_one.pow 2)))
  · intro t
    simpa only [fermiVelocity_metric_period_one] using
      fermiPrimitive_pairing_le_speed ell (r t) (θ t) (deriv r t) (deriv θ t)

/-- In upper-half-plane coordinates, the integral of `dx/y` is bounded by
the integrated hyperbolic speed of the same path. -/
theorem abs_parabolic_path_trace_le_length {a b : ℝ} (hab : a ≤ b)
    {x y : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hpos : ∀ t, 0 < y t) :
    |∫ t in a..b, parabolicPrimitiveCoefficient (y t) * deriv x t| ≤
      ∫ t in a..b, Real.sqrt (poincareTangentNormSq ⟨⟨x t, y t⟩, hpos t⟩
        (deriv (fun s => (x s, y s)) t)) := by
  have hder (t : ℝ) : deriv (fun s => (x s, y s)) t = (deriv x t, deriv y t) :=
    (((hx.differentiable one_ne_zero t).hasDerivAt).prodMk
      (hy.differentiable one_ne_zero t).hasDerivAt).deriv
  have hpair : Continuous (fun t => parabolicPrimitiveCoefficient (y t) * deriv x t) := by
    unfold parabolicPrimitiveCoefficient
    exact (hy.continuous.inv₀ (fun t => (hpos t).ne')).mul hx.continuous_deriv_one
  simp_rw [hder]
  apply abs_traceIntegral_le_length hab hpair
  · exact Real.continuous_sqrt.comp
      (((hx.continuous_deriv_one.pow 2).add (hy.continuous_deriv_one.pow 2)).div
        (hy.continuous.pow 2) (fun t => pow_ne_zero _ (hpos t).ne'))
  · intro t
    exact parabolicPrimitive_pairing_le_speed ⟨⟨x t, y t⟩, hpos t⟩ (deriv x t, deriv y t)

/-- For constant radius or height the trace pairing integrates to the
fixed coefficient times the lifted angular displacement. -/
theorem traceIntegral_const_coefficient (k a b : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    (∫ t in a..b, k * deriv θ t) = k * (θ b - θ a) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hθ.differentiable one_ne_zero t)
      (hθ.continuous_deriv_one.intervalIntegrable a b)]

/-- Taking the smaller side of a partition is 1-Lipschitz in either side's
area when the total area is fixed. -/
theorem abs_smaller_area_change_le (total before after : ℝ) :
    |min after (total - after) - min before (total - before)| ≤ |after - before| := by
  have hright : min after (total - after) ≤
      min (before + |after - before|) (total - before + |after - before|) :=
    min_le_min (by linarith [le_abs_self (after - before)])
      (by linarith [neg_abs_le (after - before)])
  have hleft : min before (total - before) ≤
      min (after + |after - before|) (total - after + |after - before|) :=
    min_le_min (by linarith [neg_abs_le (after - before)])
      (by linarith [le_abs_self (after - before)])
  rw [min_add_add_right] at hleft hright
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- From the sum of oriented trace contributions, transfer each component's
length bound to the change of the smaller side area. -/
theorem smaller_area_le_of_signed_traces {ι : Type*} (s : Finset ι) (trace length : ι → ℝ)
    (total before after : ℝ) (harea : after - before = ∑ i ∈ s, trace i)
    (hbound : ∀ i ∈ s, |trace i| ≤ length i) :
    min before (total - before) - (∑ i ∈ s, length i) ≤ min after (total - after) := by
  have h := abs_smaller_area_change_le total before after
  rw [harea] at h
  have hsum : |∑ i ∈ s, trace i| ≤ ∑ i ∈ s, length i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)
  linarith [(abs_le.mp (h.trans hsum)).1]

private theorem parallel_side_label (label : ℕ → Bool) (m : ℕ)
    (h : ∀ j < m, label (j + 1) = !label j) :
    label m = if m % 2 = 0 then label 0 else !label 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hprev j (hj : j < m) := h j (Nat.lt_succ_of_lt hj)
      rw [h m (Nat.lt_succ_self m), ih hprev]
      by_cases hmod : m % 2 = 0
      · have hs : (m + 1) % 2 ≠ 0 := by omega
        simp [hmod, hs]
      · have hs : (m + 1) % 2 = 0 := by omega
        simp [hmod, hs]

/-- The two exterior side labels of an ordered family of parallel interfaces
are distinct exactly when the number of interfaces is odd. -/
theorem parallel_sides_differ_iff_odd (label : ℕ → Bool) (m : ℕ)
    (h : ∀ j < m, label (j + 1) = !label j) : label m ≠ label 0 ↔ m % 2 = 1 := by
  rw [parallel_side_label label m h]
  by_cases hmod : m % 2 = 0
  · simp [hmod]
  · have hodd : m % 2 = 1 := by omega
    cases label 0 <;> simp [hodd]

end WP.Spectral.RelativeGeodesic
