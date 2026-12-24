import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSeries

/-! The logarithm of the geometric series, integrated with any nonnegative power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def zs (n : ℕ) := ∑' i : ℕ, 1 / (i + 1 : ℝ) ^ (n+2)

theorem zsum (n : ℕ) :
    HasSum (fun i : ℕ => 1 / (i + 1 : ℝ) ^ (n+2)) (zs n) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < n+2 by omega))
  simp only [Nat.cast_add_one] at h
  exact h.hasSum

theorem zpos (n : ℕ) : 0 < zs n := by
  unfold zs
  exact (zsum n).summable.tsum_pos (fun i => by positivity) 0 (by positivity)

def logSeries (n : ℕ) (c z : ℝ) := z ^ n * -Real.log (1 - Real.exp (-c * z))

theorem series_integral (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ z in Ioi (0 : ℝ), logSeries n c z) = n.factorial / c ^ (n+1) * zs n := by
  have hi (i : ℕ) : IntegrableOn (summand n c i) (Ioi (0 : ℝ)) := by
    by_contra h
    exact (show 0 < n.factorial / c ^ (n+1) * (1 / (i + 1 : ℝ) ^ (n+2)) by
      positivity).ne' ((summand_integral n hc i).symm.trans (integral_undef h))
  have hz := (zsum n).mul_left (n.factorial / c ^ (n+1))
  have hs : Summable fun i => ∫ z in Ioi (0 : ℝ), ‖summand n c i z‖ := by
    have hterm (i : ℕ) : (∫ z in Ioi (0 : ℝ), ‖summand n c i z‖) =
        n.factorial / c ^ (n+1) * (1 / (i + 1 : ℝ) ^ (n+2)) := by
      rw [← summand_integral n hc]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz'
      have : 0 < z := hz'
      exact Real.norm_of_nonneg (by unfold summand; positivity)
    simp_rw [hterm]
    exact hz.summable
  calc
    _ = ∫ z in Ioi (0 : ℝ), ∑' i, summand n c i z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz'
      exact (summand_sum n hc hz').tsum_eq.symm
    _ = ∑' i, ∫ z in Ioi (0 : ℝ), summand n c i z :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by
      simp_rw [summand_integral n hc]
      exact hz.tsum_eq

theorem series_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (logSeries n c) (Ioi (0 : ℝ)) := by
  by_contra h
  have hp := zpos n
  exact (show 0 < n.factorial / c ^ (n+1) * zs n by positivity).ne'
    ((series_integral n hc).symm.trans (integral_undef h))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
