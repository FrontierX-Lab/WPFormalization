import Math.Analysis.EuclideanDisk.EuclideanSegmentEnergy
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open Set Metric MeasureTheory
open scoped Pointwise

namespace WP.Analysis

theorem affinePath_barycentric (x y : ℂ) (t : ℝ) :
    affinePath x y t = (1 - t) • x + t • y := by
  unfold affinePath
  rw [smul_sub, sub_smul, one_smul]
  abel

theorem affinePath_mem_ball {c x y : ℂ} {r t : ℝ}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) (ht : t ∈ Icc (0 : ℝ) 1) :
    affinePath x y t ∈ ball c r := by
  rw [affinePath_barycentric]
  exact convex_ball c r hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- For the first half of a segment, the change of the first endpoint has a
Lebesgue Jacobian bounded below by one quarter. The whole segment stays in the disk. -/
theorem disk_affine_slice_le {c y : ℂ} {r t : ℝ} (hy : y ∈ ball c r)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (g : ℂ → ℝ) (hg : Continuous g) (hNonneg : ∀ z, 0 ≤ g z) :
    (∫ x in ball c r, g (affinePath x y t)) ≤ 4 * ∫ x in ball c r, g x := by
  let B := ball c r
  let G := B.indicator g
  let a := 1 - t
  let d := t • y
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have ha : 0 < a := by dsimp only [a]; linarith [ht.2]
  have ha2 : (1 / 4 : ℝ) ≤ a ^ 2 := by
    have hHalf : (1 / 2 : ℝ) ≤ a := by dsimp only [a]; linarith [ht.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hHalf) (show 0 ≤ a + 1 / 2 by positivity)]
  have hI : IntegrableOn g B :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hG : Integrable G := (integrable_indicator_iff isOpen_ball.measurableSet).2 hI
  have hA : Integrable (fun x => G (a • x + d)) := (hG.comp_add_right d).comp_smul ha.ne'
  have hEq : (∫ x in B, g (affinePath x y t)) = ∫ x in B, G (a • x + d) := by
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    have hMem := affinePath_mem_ball hx hy ht'
    have hAff : affinePath x y t = a • x + d := affinePath_barycentric x y t
    change g (affinePath x y t) = B.indicator g (a • x + d)
    rw [← hAff, Set.indicator_of_mem hMem]
  have hEval : (∫ x, G (a • x + d)) = (a ^ 2)⁻¹ * ∫ x in B, g x := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun x => G (x + d)) a (hR := ha.le),
      Complex.finrank_real_complex, integral_add_right_eq_self G d, smul_eq_mul]
    rw [show G = B.indicator g from rfl, integral_indicator isOpen_ball.measurableSet]
  rw [hEq]
  calc
    _ ≤ ∫ x, G (a • x + d) := setIntegral_le_integral hA (ae_of_all _ fun x => by
      change 0 ≤ B.indicator g (a • x + d)
      by_cases h : a • x + d ∈ B
      · rw [Set.indicator_of_mem h]; exact hNonneg _
      · rw [Set.indicator_of_notMem h])
    _ = _ := hEval
    _ ≤ 4 * ∫ x in B, g x := by
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hNonneg)
      have h := (inv_le_inv₀ (sq_pos_of_pos ha) (by norm_num : 0 < (1 / 4 : ℝ))).2 ha2
      norm_num at h ⊢
      exact h

end WP.Analysis
