import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleSpeed

/-! A real lift of the invariant ratio stays on the principal logarithm branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def offsetArgument (r : ℂ) : ℝ := (Complex.log r).im / (2 * Real.pi)

theorem offset_near {w f : ℂ} (hw : ‖w‖ = 1) (hf : ‖f‖ = 1) (hd : ‖w - f‖ ≤ 1 / 2) :
    ContinuousAt offsetArgument (w / f) ∧ wave (offsetArgument (w / f)) = w / f := by
  have hn : f ≠ 0 := norm_ne_zero_iff.mp (by simp [hf])
  have hs : w / f ∈ Complex.slitPlane := by
    have ht : ‖w / f - 1‖ ≤ 1 / 2 := by rw [div_sub_one hn,norm_div,hf,div_one]; exact hd
    have hr := (Complex.abs_re_le_norm (w / f - 1)).trans ht
    rw [Complex.sub_re,Complex.one_re] at hr
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_le.mp hr).1]))
  refine ⟨(Complex.continuous_im.continuousAt.comp
    (Complex.contDiffAt_log (n := 1) hs).continuousAt).div_const _,?_⟩
  let r := w / f
  have hr : ‖r‖ = 1 := by simp [r,hw,hf]
  have hl : ((Complex.log r).im : ℂ) * Complex.I = Complex.log r := by
    simpa only [Complex.log_re,hr,Real.log_one,Complex.ofReal_zero,zero_add] using
      Complex.re_add_im (Complex.log r)
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold wave offsetArgument
  change Complex.exp (↑((Complex.log r).im / (2 * Real.pi)) *
    (2 * (Real.pi : ℂ) * Complex.I)) = r
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,← mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hp),hl]
  exact Complex.exp_log (norm_ne_zero_iff.mp (by simp [hr]))

def realCorrection (z : ℂ) (B : ℝ) (w : ℂ) := B + offsetArgument (w / unitPhase z B)

theorem realCorrection_eq {z w : ℂ} {B : ℝ} (hf : ‖unitPhase z B‖ = 1)
    (hw : ‖w‖ = 1) (hd : ‖w - unitPhase z B‖ ≤ 1 / 2) :
    unitPhase z (realCorrection z B w) = w := by
  have ha := (offset_near hw hf hd).2
  have hn : unitPhase z B ≠ 0 := norm_ne_zero_iff.mp (by simp [hf])
  change z / (‖z‖ : ℂ) * wave (B + offsetArgument (w / unitPhase z B)) = w
  rw [wave_add,← mul_assoc,ha]
  exact mul_div_cancel₀ _ hn

theorem realCorrection_continuous {Y : Type} [TopologicalSpace Y]
    {z w : Y → ℂ} {B : Y → ℝ} {y : Y}
    (hB : ContinuousAt B y) (hc : ContinuousAt (fun u => unitPhase (z u) (B u)) y)
    (hf : ‖unitPhase (z y) (B y)‖ = 1) (hc' : ContinuousAt w y) (hw : ‖w y‖ = 1)
    (hd : ‖w y - unitPhase (z y) (B y)‖ ≤ 1 / 2) :
    ContinuousAt (fun u => realCorrection (z u) (B u) (w u)) y := by
  have hn : unitPhase (z y) (B y) ≠ 0 := norm_ne_zero_iff.mp (by simp [hf])
  exact hB.add ((offset_near hw hf hd).1.comp
    (f := fun u => w u / unitPhase (z u) (B u)) (hc'.div hc hn))

theorem realCorrection_shift {z w z' w' : ℂ} {B B' : ℝ}
    (h : w' / unitPhase z' B' = w / unitPhase z B) :
    realCorrection z' B' w' - B' = realCorrection z B w - B := by
  simp only [realCorrection,h,add_sub_cancel_left]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
