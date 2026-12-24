import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A fixed nonnegative scaled spectral test controls the mass in the
corresponding symmetric window whenever the test is positive near zero. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The upper bounds for fixed-profile compressed spectral tests imply the
same polynomial mass bound for the nonnegative scattering phase windows. -/
theorem phase_window_bound_of_scaled_test
    (S w : ℝ → ℝ) (hS : Continuous S) (hS₀ : ∀ r, 0≤S r)
    (hw : Continuous w) (hw₀ : ∀ r, 0≤w r) (hOne : 0<w 0)
    (C : ℝ) (hC : 0≤C) (k : ℕ)
    (hTest : ∀ R : ℝ, 1≤R → Integrable (fun r => w (r/R)*S r) ∧
      (∫ r, w (r/R)*S r) ≤ C*(R+1)^k) :
    ∃ D : ℝ, 0≤D ∧ ∀ R : ℝ, 0≤R → (∫ r in Icc (-R) R,S r) ≤ D*(R+1)^k := by
  let a := w 0/2
  have ha : 0<a := half_pos hOne
  have hNear : ∀ᶠ r in nhds (0:ℝ), a < w r :=
    (hw.continuousAt : ContinuousAt w 0).eventually (Ioi_mem_nhds (by dsimp [a]; linarith))
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let q := max 1 (2/ε)
  have hq : 1≤q := le_max_left _ _
  have hqpos : 0<q := zero_lt_one.trans_le hq
  have hεq : 2/ε≤q := le_max_right _ _
  let D := C*(q+1)^k/a
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro R hR
  let T := q*(R+1)
  have hT : 1≤T := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hTpos : 0<T := zero_lt_one.trans_le hT
  have hScaled (r : ℝ) (hr : r∈Icc (-R) R) : a≤w (r/T) := by
    apply le_of_lt (hBall _ ?_)
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hTpos]
    have hRabs : |r|≤R := abs_le.mpr hr
    have hE : 2≤ε*q := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hεq
    apply (div_lt_iff₀ hTpos).mpr
    calc
      |r| ≤ R := hRabs
      _ < 2*(R+1) := by linarith
      _ ≤ ε*T := by
        dsimp only [T]
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hE (by positivity)
  have hSI : IntegrableOn S (Icc (-R) R) := hS.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨hI,hInt⟩ := hTest T hT
  have hLocal : a*(∫ r in Icc (-R) R,S r) ≤ ∫ r, w (r/T)*S r := by
    rw [←integral_const_mul]
    trans ∫ r in Icc (-R) R, w (r/T)*S r
    · apply setIntegral_mono_on (hSI.const_mul a) hI.integrableOn measurableSet_Icc
      exact fun r hr => mul_le_mul_of_nonneg_right (hScaled r hr) (hS₀ r)
    · exact setIntegral_le_integral hI (Eventually.of_forall fun r => mul_nonneg (hw₀ _) (hS₀ r))
  have hPow : (T+1)^k ≤ ((q+1)*(R+1))^k := by
    apply pow_le_pow_left₀ (by positivity)
    change q*(R+1)+1≤(q+1)*(R+1)
    nlinarith only [hR]
  have hUpper := hLocal.trans (hInt.trans (mul_le_mul_of_nonneg_left hPow hC))
  have hD : D*(R+1)^k*a=C*((q+1)*(R+1))^k := by
    dsimp [D]
    rw [mul_pow]
    field_simp
  apply (mul_le_mul_iff_right₀ ha).mp
  exact hUpper.trans_eq (by rw [mul_comm a, hD])

end WP.V5.Stage1.RegularizedHeat
