import Papers.WP.Proof.Local.AngularCyclicBound

/-! At a corner of the simplex one Bessel factor cancels one power of the angle deficit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

theorem cyclic_sector {e x y z : ℝ} (he : 0 < e) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = Real.pi) :
    |cyclicCotangent e x y z| ≤ 1 + 3 * Real.pi^4 / (Real.pi-z)^2 := by
  have hy : 0 < y := hx.trans_le hxy
  have hz : 0 < z := hy.trans_le hyz
  have hx' : x < Real.pi := by linarith
  have hy' : y < Real.pi := by linarith
  have hz' : z < Real.pi := by linarith
  have hZ : z = Real.pi - x - y := by linarith
  have hID := angularSimplex_cotangent_identity x y hx hy (by linarith)
  have hL (u : ℝ) (hu : 0 < u) (hs : u ≤ Real.pi/2) (hb : Real.pi-z ≤ 2*u) :
      (Real.pi-z)/Real.pi ≤ Real.sin u := by
    refine le_trans ?_ (Real.mul_le_sin hu.le hs)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb Real.pi_pos.le
  apply cyclic_bound he (sub_pos.mpr hz') (Real.sin_pos_of_pos_of_lt_pi hx hx')
    (Real.sin_pos_of_pos_of_lt_pi hy hy') (Real.sin_pos_of_pos_of_lt_pi hz hz')
  · exact (Real.sin_le hx.le).trans (by linarith)
  · exact (Real.sin_le hy.le).trans (by linarith)
  · simpa only [Real.sin_pi_sub] using Real.sin_le (sub_pos.mpr hz').le
  · exact hL y hy (by linarith) (by linarith)
  · by_cases h : z ≤ Real.pi/2
    · exact hL z hz h (by linarith)
    · simpa only [Real.sin_pi_sub] using hL (Real.pi-z) (by linarith) (by linarith) (by linarith)
  · rw [hZ]
    exact hID

def cornerCost (C : ℝ) := (C * Real.pi)^2 * C * (Real.pi^2 + 3 * Real.pi^4)

theorem weighted_sector {C e x y z : ℝ} (hC : 0 < C)
    (hH : ∀ t ∈ Ioo (0 : ℝ) Real.pi, |H t| ≤ C * (Real.pi - t))
    (he : 0 < e) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = Real.pi) :
    |H x * H y * H z * cyclicCotangent e x y z| ≤ cornerCost C / (Real.pi-z) := by
  have hy : 0 < y := hx.trans_le hxy
  have hz : 0 < z := hy.trans_le hyz
  have hx' : x < Real.pi := by linarith
  have hy' : y < Real.pi := by linarith
  have hz' : z < Real.pi := by linarith
  have hd := sub_pos.mpr hz'
  have h₁ := (hH x ⟨hx,hx'⟩).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hx.le) hC.le)
  have h₂ := (hH y ⟨hy,hy'⟩).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hy.le) hC.le)
  rw [abs_mul,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    (hH z ⟨hz,hz'⟩) (abs_nonneg _) (by positivity)) (cyclic_sector he hx hxy hyz hs)
    (abs_nonneg _) (by positivity)).trans ?_
  unfold cornerCost
  field_simp
  nlinarith

end WP.V5.Brownian.StationaryAnalytic
