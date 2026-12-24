import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Orbits
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Actual original one-curve inverse-length expectation, with fixed physical normalization. -/

noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.InverseShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation

def lowtailBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem lowtailBump_test : HuangTest lowtailBump 2 1 := by
  refine ⟨by norm_num, by norm_num, lowtailBump.continuous.measurable, ?_, ?_, ?_⟩
  · exact lowtailBump.neg
  · intro x
    rw [abs_of_nonneg lowtailBump.nonneg]
    exact lowtailBump.le_one
  · intro x hx
    apply lowtailBump.zero_of_le_dist
    simpa only [dist_zero_right, Real.norm_eq_abs, lowtailBump] using hx.le

theorem lowtailBump_small (t : ℝ) (ht : |t| ≤ 1) : lowtailBump t = 1 := by
  apply lowtailBump.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, lowtailBump] using ht

/-- A fixed positive primitive coefficient, uniform even as length tends to zero. -/
theorem short_primitive_weight_lower (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ Real.exp 1 * (t * lowtailBump t / Real.sinh (t/2)) := by
  rw [lowtailBump_small t (by rwa [abs_of_pos ht]), mul_one]
  have hs : 0 < Real.sinh (t/2) := Real.sinh_pos_iff.mpr (by positivity)
  have he : Real.exp (-(t/2)) = Real.exp (t/2) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hsin : 2 * Real.sinh (t/2) ≤ Real.exp (t/2) * t := by
    rw [Real.sinh_eq, he]
    nlinarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos (t/2)).le]
  have hmono : Real.exp (t/2) * t ≤ Real.exp 1 * t :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) ht.le
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hs).mpr
  nlinarith

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)

theorem actual_orbital_bump_nonnegative {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ huangPrimitiveOrbital H X lowtailBump 2 := by
  apply Finset.sum_nonneg
  intro gamma _
  apply Finset.sum_nonneg
  intro nu _
  apply div_nonneg (mul_nonneg (H.length_pos gamma).le lowtailBump.nonneg)
  exact Real.sinh_nonneg_iff.mpr (div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (H.length_pos gamma).le) (by norm_num))

/-- Once per original unoriented simple class; the full all-repetition orbital
contains its first repetition, with no orientation factor inserted. -/
theorem actual_simple_count_le_orbital {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    simpleCountWeight (H := H) X ≤
      ENNReal.ofReal (Real.exp 1 * huangPrimitiveOrbital H X lowtailBump 2) := by
  classical
  have hnn (gamma : H.Primitive g n X) (nu : ℕ) :
      0 ≤ H.length gamma * lowtailBump ((nu : ℝ) * H.length gamma) /
        Real.sinh ((nu : ℝ) * H.length gamma / 2) := by
    apply div_nonneg (mul_nonneg (H.length_pos gamma).le lowtailBump.nonneg)
    exact Real.sinh_nonneg_iff.mpr (div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (H.length_pos gamma).le) (by norm_num))
  have hreal : (∑ _gamma ∈ simpleLengthFamily (H := H) X 1, (1 : ℝ)) ≤
      Real.exp 1 * huangPrimitiveOrbital H X lowtailBump 2 := by
    unfold huangPrimitiveOrbital
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ gamma ∈ simpleLengthFamily (H := H) X 1,
          Real.exp 1 * ∑ nu ∈ Finset.Icc 1 ⌊2 / H.length gamma⌋₊,
            H.length gamma * lowtailBump ((nu : ℝ) * H.length gamma) /
              Real.sinh ((nu : ℝ) * H.length gamma / 2) := by
        apply Finset.sum_le_sum
        intro gamma hg
        have hlen := ((mem_simpleLengthFamily (H := H) X 1 gamma).mp hg).1
        have hmem : (1 : ℕ) ∈ Finset.Icc 1 ⌊2 / H.length gamma⌋₊ := by
          simp only [Finset.mem_Icc, le_refl, true_and]
          apply (Nat.le_floor_iff (div_nonneg (by norm_num) (H.length_pos gamma).le)).mpr
          apply (le_div_iff₀ (H.length_pos gamma)).mpr
          norm_num only [Nat.cast_one, one_mul]
          linarith
        have hsingle := Finset.single_le_sum (fun nu _ => hnn gamma nu) hmem
        have hl := short_primitive_weight_lower (H.length gamma) (H.length_pos gamma) hlen
        simp only [Nat.cast_one, one_mul] at hsingle
        exact hl.trans (mul_le_mul_of_nonneg_left hsingle (Real.exp_pos 1).le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun gamma hg => (H.mem_shortPrimitive X 2 gamma).mpr
          (((mem_simpleLengthFamily (H := H) X 1 gamma).mp hg).1.trans (by norm_num)))
        (fun gamma _ _ => mul_nonneg (Real.exp_pos 1).le
          (Finset.sum_nonneg (fun nu _ => hnn gamma nu)))
  have he : simpleCountWeight (H := H) X =
      ENNReal.ofReal (∑ _gamma ∈ simpleLengthFamily (H := H) X 1, (1 : ℝ)) := by
    simp [simpleCountWeight]
  rw [he]
  exact ENNReal.ofReal_le_ofReal hreal

end WP.V5.Spectral.InverseShort
