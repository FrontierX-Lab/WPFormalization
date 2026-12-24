import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutReflect

/-! All odd moments of the normalized physical gap on the positive chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def value (n : ℕ) (x y : ℝ) := (oddPart n (x+y) + oddPart n (x-y)) / x

theorem boundary (n : ℕ) (x y : ℝ) :
    IntegrableOn (fun t => t ^ n * fourMarkedBoundaryGap x y t) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), t ^ n * fourMarkedBoundaryGap x y t) =
        moment n (x+y) + moment n (x-y) - moment n (-x+y) - moment n (-x-y) := by
  simp_rw [fourMarkedBoundaryGap_eq_gapLogarithms, mul_sub, mul_add]
  have hu := mono n (x + y)
  have hv := mono n (x - y)
  have hw := mono n (-x + y)
  have hd := mono n (-x - y)
  have huv : IntegrableOn (fun t : ℝ => t ^ n * fourMarkedGapLogarithm (x + y) t +
      t ^ n * fourMarkedGapLogarithm (x - y) t) (Ioi 0) := hu.add hv
  have huvw : IntegrableOn (fun t : ℝ => t ^ n * fourMarkedGapLogarithm (x + y) t +
      t ^ n * fourMarkedGapLogarithm (x - y) t - t ^ n * fourMarkedGapLogarithm (-x + y) t)
      (Ioi 0) := huv.sub hw
  refine ⟨huvw.sub hd,?_⟩
  rw [integral_sub huvw hd, integral_sub huv hw, integral_add hu hv]
  rfl

theorem normalized (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    IntegrableOn (fun t => t ^ n * fourMarkedNormalizedGap x y t) (Ioi (0 : ℝ)) := by
  simp only [fourMarkedNormalizedGap,ite_eq_right hx.ne',← mul_div_assoc]
  exact (boundary n x y).1.div_const _

theorem evaluate {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (∫ t in Ioi (0 : ℝ), t ^ n * fourMarkedNormalizedGap x y t) = value n x y := by
  simp only [fourMarkedNormalizedGap,ite_eq_right hx.ne',← mul_div_assoc]
  rw [integral_div,(boundary n x y).2,value,← odd_part hn,← odd_part hn,
    show -x + y = -(x - y) by ring, show -x - y = -(x + y) by ring]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
