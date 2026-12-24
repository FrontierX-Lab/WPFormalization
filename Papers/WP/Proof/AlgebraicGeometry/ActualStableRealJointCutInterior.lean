import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFubini

/-! Every ordered pair of odd divided powers contributes a single higher odd moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

theorem double_to_single (n m : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hn : ∀ u, 0 ≤ f u) (hi : Integrable (fun u => M (n + m + 1) u * f u) pos) :
    (∫ t, ∫ s, M n t * M m s * f (t+s) ∂pos ∂pos) =
      ∫ u, M (n + m + 1) u * f u ∂pos := by
  have h := integral_integral_swap (segment_fubini n m hf hn hi)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (segment_translate n m f ht).symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (segment_integral n m f hu).2

theorem divided (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Integrable (fun t => M n t * fourMarkedNormalizedGap x y t) pos := by
  simp only [M,div_mul_eq_mul_div]
  exact (normalized n hx y).div_const _

theorem divided_value {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (∫ t, M n t * fourMarkedNormalizedGap x y t ∂pos) =
      value n x y / n.factorial := by
  simp only [M,div_mul_eq_mul_div]
  rw [integral_div,evaluate hn hx]

theorem double_value {n m : ℕ} (hn : Odd n) (hm : Odd m) {x : ℝ} (hx : 0 < x) :
    (∫ t, ∫ s, M n t * M m s * fourMarkedNormalizedGap x 0 (t+s) ∂pos ∂pos) =
      value (n + m + 1) x 0 / (n + m + 1).factorial := by
  have ho : Odd (n + m + 1) := (hn.add_odd hm).add_odd odd_one
  exact (double_to_single n m (fourMarkedNormalizedGap_measurable x 0)
    (fun u => fourMarkedNormalizedGap_nonneg x 0 u hx.le) (divided _ hx 0)).trans
      (divided_value ho hx 0)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
