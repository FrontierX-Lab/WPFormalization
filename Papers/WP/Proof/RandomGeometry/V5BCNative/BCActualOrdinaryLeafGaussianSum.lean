import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafEnvelope
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! A uniform shifted-lattice sum bound for the original red-leaf Gaussian envelope. -/

noncomputable section

set_option autoImplicit false

open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem geometricInv_bound (u : ℝ) (hu : 0 < u) :
    (1 - Real.exp (-u))⁻¹ ≤ 1 + u⁻¹ := by
  have hExp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hPos : 0 < 1 + u := by positivity
  have hInv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hPos hExp
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  apply (inv_le_iff_one_le_mul₀' (sub_pos.mpr hlt)).mpr
  calc
    1 = (1 - (1 + u)⁻¹) * (1 + u⁻¹) := by
      field_simp [hu.ne', hPos.ne']
      ring
    _ ≤ (1 - Real.exp (-u)) * (1 + u⁻¹) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hInv 1) (by positivity)

private theorem integerExponential_tsum_le (u : ℝ) (hu : 0 < u) :
    (∑' j : ℤ, ENNReal.ofReal (Real.exp (-u * |(j : ℝ)|))) ≤
      ENNReal.ofReal (2 * (1 + u⁻¹)) := by
  let G (j : ℤ) := ENNReal.ofReal (Real.exp (-u * |(j : ℝ)|))
  let r := Real.exp (-u)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : |r| < 1 := by
    rw [abs_of_nonneg hr₀]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hNat (n : ℕ) : G n = ENNReal.ofReal (r ^ n) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [G, Int.cast_natCast, abs_of_nonneg hn, r, ← Real.exp_nat_mul]
    congr 2
    ring
  have hNeg (n : ℕ) : G (-(n + 1 : ℤ)) ≤ G n := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n),
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
    linarith
  change (∑' j : ℤ, G j) ≤ _
  rw [← tsum_nat_add_neg_add_one ENNReal.summable]
  calc
    _ ≤ ∑' n : ℕ, 2 * G n := ENNReal.tsum_le_tsum fun n => by
      rw [two_mul]
      exact add_le_add le_rfl (hNeg n)
    _ = ENNReal.ofReal (2 * (1 - r)⁻¹) := by
      simp_rw [hNat, ENNReal.tsum_mul_left]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr₀ n)
        (summable_geometric_of_abs_lt_one hr), tsum_geometric_of_abs_lt_one hr,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (geometricInv_bound u hu) (by norm_num))

/-- Uniform lattice envelope for positive Gaussian curvature, allowing an
arbitrary real center and any spacing scale at least one. -/
theorem actualOrdinary_shiftedGaussian_tsum_le (c : ℝ) (hc : 0 < c)
    (a s : ℝ) (hs : 1 ≤ s) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (((n : ℝ) - a) / s)^2))) ≤
      ENNReal.ofReal (2 * Real.exp (2 * c) * (1 + c⁻¹) * s) := by
  let k : ℤ := ⌊a⌋
  let G (j : ℤ) := ENNReal.ofReal (Real.exp (-(c / s) * |(j : ℝ)|))
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hA : |a - (k : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a]
  have hPoint (n : ℕ) :
      ENNReal.ofReal (Real.exp (-c * (((n : ℝ) - a) / s)^2)) ≤
        ENNReal.ofReal (Real.exp (2*c)) * G ((n : ℤ) - k) := by
    let x := ((n : ℝ) - a) / s
    have hDistance : |(n : ℝ) - (k : ℝ)| / s ≤ |x| + 1 := by
      have hAbs : |(n : ℝ) - (k : ℝ)| ≤ |(n : ℝ) - a| + 1 := by
        rw [show (n : ℝ) - (k : ℝ) = ((n : ℝ) - a) + (a - (k : ℝ)) by ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hA)
      rw [show |x| = |(n : ℝ) - a| / s by
        simp only [x, abs_div, abs_of_pos hs₀]]
      exact (div_le_div_of_nonneg_right hAbs hs₀.le).trans (by
        rw [add_div]
        exact add_le_add le_rfl ((div_le_one hs₀).2 hs))
    have hSquare : |x| ≤ x^2 + 1 := by
      nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [Int.cast_sub, Int.cast_natCast]
    have hDistance' : |(n : ℝ) - (k : ℝ)| / s ≤ x^2 + 2 :=
      hDistance.trans (by linarith only [hSquare])
    have hExp := mul_le_mul_of_nonneg_left hDistance' hc.le
    change -c * x^2 ≤ 2*c + -(c / s) * |(n : ℝ) - (k : ℝ)|
    linarith only [hExp, show c * (|(n : ℝ) - (k : ℝ)| / s) =
      (c / s) * |(n : ℝ) - (k : ℝ)| by ring]
  have hInject : Function.Injective (fun n : ℕ => (n : ℤ) - k) := by
    intro i j h
    change (i : ℤ) - k = (j : ℤ) - k at h
    exact_mod_cast (sub_left_inj.mp h)
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (2*c)) * G ((n : ℤ) - k) :=
      ENNReal.tsum_le_tsum hPoint
    _ ≤ ENNReal.ofReal (Real.exp (2*c)) * ∑' j : ℤ, G j := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ENNReal.tsum_comp_le_tsum_of_injective hInject G
    _ ≤ ENNReal.ofReal (Real.exp (2*c)) * ENNReal.ofReal (2 * (1 + (c / s)⁻¹)) :=
      by
        gcongr
        exact integerExponential_tsum_le (c / s) (div_pos hc hs₀)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have hRecip : (c / s)⁻¹ = s * c⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rw [hRecip]
      have hCoeff : 1 + s * c⁻¹ ≤ (1 + c⁻¹) * s := by nlinarith only [hs]
      calc
        Real.exp (2*c) * (2 * (1 + s * c⁻¹)) ≤
            Real.exp (2*c) * (2 * ((1 + c⁻¹) * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCoeff (by norm_num))
            (Real.exp_pos _).le
        _ = _ := by ring

end WP.V5.Brownian.BC.OrdinaryOffspring
