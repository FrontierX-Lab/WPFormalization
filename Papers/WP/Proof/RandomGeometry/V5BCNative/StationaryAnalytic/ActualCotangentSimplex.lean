import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The cotangent identity on the original angular simplex and the
one-sided singularity of the actual critical Bessel-weighted cotangent. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.StationaryAnalytic

open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

/-- Hermite's cotangent identity on the interior of the original
three-angle simplex. -/
theorem angularSimplex_cotangent_identity (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a + b < Real.pi) :
    let c := Real.pi-a-b
    Real.cot a * Real.cot b + Real.cot b * Real.cot c + Real.cot c * Real.cot a = 1 := by
  intro c
  have ha' : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hb' : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsum : 0 < Real.sin (a+b) := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) h
  have hc : c = Real.pi-(a+b) := by dsimp [c]; ring
  rw [hc]
  simp only [Real.cot_eq_cos_div_sin,Real.cos_pi_sub,Real.sin_pi_sub]
  field_simp [ha'.ne',hb'.ne',hsum.ne']
  rw [Real.sin_add,Real.cos_add]
  ring

/-- The actual order-zero trace kills the cotangent singularity at the
right endpoint. A reciprocal left-angle bound therefore holds globally. -/
theorem actual_H_mul_cot_abs_le_inv :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioo (0 : ℝ) Real.pi, |H t * Real.cot t| ≤ K / t := by
  obtain ⟨c,C,hc,hC,hB⟩ := actual_H_linear_boundary_bounds_closed
  let K := C*Real.pi^2/2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro t ht
  have hSin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hBnd := hB t ⟨ht.1.le,ht.2.le⟩
  have hH : 0 ≤ H t := (mul_nonneg hc.le (sub_nonneg.mpr ht.2.le)).trans hBnd.1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKscale : K*(2/Real.pi) = C*Real.pi := by
    dsimp [K]
    field_simp [Real.pi_ne_zero]
  have hCot : |H t * Real.cot t| ≤ H t / Real.sin t := by
    rw [Real.cot_eq_cos_div_sin,abs_mul,abs_div,abs_of_nonneg hH,abs_of_pos hSin]
    calc
      _ ≤ H t * (1 / Real.sin t) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_cos_le_one t) hSin.le) hH
      _ = H t / Real.sin t := by ring
  have htH : H t * t ≤ K * Real.sin t := by
    by_cases hHalf : t ≤ Real.pi/2
    · have hS := Real.mul_le_sin ht.1.le hHalf
      have hLocal : H t ≤ C*Real.pi := hBnd.2.trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1.le) hC.le)
      calc
        _ ≤ (C*Real.pi)*t := mul_le_mul_of_nonneg_right hLocal ht.1.le
        _ = K*((2/Real.pi)*t) := by rw [← mul_assoc,hKscale]
        _ ≤ _ := mul_le_mul_of_nonneg_left hS hK
    · have hS := Real.mul_le_sin (sub_nonneg.mpr ht.2.le)
        (show Real.pi-t ≤ Real.pi/2 by linarith)
      rw [Real.sin_pi_sub] at hS
      calc
        _ ≤ (C*(Real.pi-t))*t := mul_le_mul_of_nonneg_right hBnd.2 ht.1.le
        _ ≤ (C*(Real.pi-t))*Real.pi :=
          mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hC.le (sub_nonneg.mpr ht.2.le))
        _ = K*((2/Real.pi)*(Real.pi-t)) := by rw [← mul_assoc,hKscale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS hK
  apply (le_div_iff₀ ht.1).2
  calc
    _ ≤ (H t / Real.sin t)*t := mul_le_mul_of_nonneg_right hCot ht.1.le
    _ = (H t*t) / Real.sin t := by ring
    _ ≤ _ := (div_le_iff₀ hSin).2 htH

end WP.V5.Brownian.StationaryAnalytic
