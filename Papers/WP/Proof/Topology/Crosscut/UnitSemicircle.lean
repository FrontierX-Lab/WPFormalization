import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

noncomputable section
open Set Metric

namespace WP.Topology.DiskCrosscut

/-- The actual upper semicircle, parametrized by its real coordinate. -/
def upperSemicircle : C(unitInterval, ℂ) where
  toFun t := ((2 * t.val - 1 : ℝ) : ℂ) +
    ((Real.sqrt (1 - (2 * t.val - 1) ^ 2) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by fun_prop

@[simp] theorem upperSemicircle_re (t : unitInterval) :
    (upperSemicircle t).re = 2 * t.val - 1 := by
  simp [upperSemicircle]

@[simp] theorem upperSemicircle_im (t : unitInterval) :
    (upperSemicircle t).im = Real.sqrt (1 - (2 * t.val - 1) ^ 2) := by
  simp [upperSemicircle]

@[simp] theorem upperSemicircle_zero : upperSemicircle 0 = -1 := by
  apply Complex.ext <;> norm_num [upperSemicircle]

@[simp] theorem upperSemicircle_one : upperSemicircle 1 = 1 := by
  apply Complex.ext <;> norm_num [upperSemicircle]

theorem upperSemicircle_injective : Function.Injective upperSemicircle := by
  intro s t he
  have hr := congrArg Complex.re he
  simp only [upperSemicircle_re] at hr
  apply Subtype.ext
  linarith

theorem upperSemicircle_norm (t : unitInterval) : ‖upperSemicircle t‖ = 1 := by
  have hnonneg : 0 ≤ 1 - (2 * t.val - 1) ^ 2 := by
    nlinarith [t.property.1, t.property.2, mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  have hs := Real.sq_sqrt hnonneg
  have hn := Complex.normSq_eq_norm_sq (upperSemicircle t)
  rw [Complex.normSq_apply, upperSemicircle_re, upperSemicircle_im] at hn
  nlinarith [norm_nonneg (upperSemicircle t)]

/-- Its range is exactly the upper closed half of the actual unit circle. -/
theorem upperSemicircle_range :
    Set.range upperSemicircle = {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨upperSemicircle_norm t, by rw [upperSemicircle_im]; positivity⟩
  · rintro ⟨hz, him⟩
    have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
      simpa only [hz] using (abs_le.mp (Complex.abs_re_le_norm z))
    let t : unitInterval := ⟨(z.re + 1) / 2, by constructor <;> linarith [hre.1, hre.2]⟩
    refine ⟨t, ?_⟩
    have ht : 2 * t.val - 1 = z.re := by dsimp [t]; ring
    have hn := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hz] at hn
    have hs : 1 - z.re ^ 2 = z.im ^ 2 := by nlinarith
    apply Complex.ext
    · simpa only [upperSemicircle_re] using ht
    · rw [upperSemicircle_im, ht, hs, Real.sqrt_sq him]

end WP.Topology.DiskCrosscut
