import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutInterior

/-! Absolute integrability for both levels of the two-cuff expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

theorem offset (n : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun s => M n s * fourMarkedNormalizedGap x 0 (t+s)) pos := by
  have he (s : ℝ) :
      M n s * fourMarkedNormalizedGap x 0 (t+s) =
        ((s^n * fourMarkedGapLogarithm (x-t) s - s^n * fourMarkedGapLogarithm (-x-t) s)
          * (2 / (n.factorial : ℝ))) / x := by
    rw [fourMarkedNormalizedGap,ite_eq_right hx.ne',fourMarkedBoundaryGap_eq_gapLogarithms]
    simp only [add_zero,sub_zero,fourMarkedGapLogarithm,
      show x - (t+s) = x-t-s by ring,show -x - (t+s) = -x-t-s by ring,M]
    ring
  simp_rw [he]
  exact (((mono n (x-t)).sub (mono n (-x-t))).mul_const _).div_const _

theorem iterated (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => ∫ s, M n t * M m s * fourMarkedNormalizedGap x 0 (t+s) ∂pos) pos := by
  have h := segment_fubini n m (fourMarkedNormalizedGap_measurable x 0)
    (fun u => fourMarkedNormalizedGap_nonneg x 0 u hx.le) (divided _ hx 0)
  refine h.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact segment_translate n m _ ht

theorem fixed (n m : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun s => M n t * M m s * fourMarkedNormalizedGap x 0 (t+s)) pos := by
  simp only [mul_assoc]
  exact (offset m hx t).const_mul _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
