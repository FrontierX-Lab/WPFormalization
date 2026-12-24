import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.ExteriorEvaluation
import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTailAnalytic

/-! The saddle bound for the actual positively truncated series in (S.6).
Only the discarded-degree exterior factor is tilted. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace WP.V5.Stage1.SublinearEnvelope

open Set Finset WP.PositiveConvolution WP.Analysis WP.V5.Stage1.GraphCoefficient WP.V5.RootFunctional
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

private lemma marked_as_real (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ioo 0 xCritical) :
    iteratedDeriv p (Phi P g) (x : ℂ) = (markedF P g p x : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using
      Phi_iteratedDeriv_real P g p x (by simpa only [abs_of_pos hx.1] using hx.2)

private lemma outside_cusp_evaluation_real (D : ComplementaryAllocation)
    (P : PsiTheory) (y : ℝ) (hy : y ∈ Ioo 0 xCritical) :
    (realSeriesValue (outsideCuspSeries D P) (y : ℂ)).re =
      ∏ i ∈ univ.erase D.root, markedF P (D.genus i) (D.degree i) y / y ^ forcedCusps D i := by
  rw [realSeriesValue_outsideCuspSeries D P y hy]
  have hterm (i : Fin D.blocks) :
      iteratedDeriv (D.degree i) (Phi P (D.genus i)) (y : ℂ) /
        (y : ℂ) ^ forcedCusps D i =
      ((markedF P (D.genus i) (D.degree i) y / y ^ forcedCusps D i : ℝ) : ℂ) := by
    rw [marked_as_real P _ _ _ hy, Complex.ofReal_div, Complex.ofReal_pow]
  simp_rw [hterm]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- The original (S.6) evaluation divided by the parent generating
function is bounded by the forced power, the exterior cusp tilt, and
the exact topological factorial quotient. The high-j sector may use
`y=x` and incur no cost depending on j. -/
theorem allocation_truncated_saddle_evaluation_bound (P : PsiTheory)
    (a : ℝ) (ha : a ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (D : ComplementaryAllocation) (r : ℕ),
      D.carrierComplexity.toNat + 2 ≤ D.g → ∀ x y : ℝ,
      x ∈ Icc 0 a → y ∈ Icc 0 a → 0 < x → x ≤ y →
      (realSeriesValue (sublinearTruncatedSeries D P r) (x : ℂ)).re /
        markedF P D.g 1 x ≤
      x ^ outsideForcedCusps D * (x / y) ^ extraCuspThreshold D r *
        (C ^ (3 * (D.carrierComplexity.toNat + D.blocks) + D.stableVertices.card + 2 +
          (if y = x then 0 else 5 * (D.outsideTopology.toNat + (D.stableVertices.card - 1))) +
          D.blocks) * Real.sqrt (D.stableVertices.card : ℝ) *
          ((∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
            ((2 * D.g - 2).factorial : ℝ))) := by
  obtain ⟨C, hC, hExterior⟩ := allocation_exterior_evaluation_bound P a ha
  refine ⟨C, hC, ?_⟩
  intro D r hg x y hx hy hx0 hxy
  have hy0 := hx0.trans_le hxy
  have hxC : x ∈ Ioo 0 xCritical := ⟨hx0, hx.2.trans_lt ha.2⟩
  have hyC : y ∈ Ioo 0 xCritical := ⟨hy0, hy.2.trans_lt ha.2⟩
  let K := keepDegrees (extraCuspThreshold D r) (outsideCuspSeries D P)
  let root := markedF P (D.genus D.root) (D.degree D.root) x
  let parent := markedF P D.g 1 x
  let t := x ^ outsideForcedCusps D
  let q := (x / y) ^ extraCuspThreshold D r
  let outer := ∏ i ∈ univ.erase D.root, markedF P (D.genus i) (D.degree i) y / y ^ forcedCusps D i
  have hRoot : 0 ≤ root := (marked_real_positive P _ _ (D.degree_pos _) _ hxC).le
  have hPar : 0 < parent := marked_real_positive P _ _ (by omega) _ hxC
  have ht : 0 ≤ t := pow_nonneg hx0.le _
  have hq : 0 ≤ q := pow_nonneg (div_nonneg hx0.le hy0.le) _
  have hReal : (realSeriesValue (sublinearTruncatedSeries D P r) (x : ℂ)).re =
      root * t * (realSeriesValue K (x : ℂ)).re := by
    rw [realSeriesValue_sublinearTruncatedSeries D P r x hxC, marked_as_real P _ _ _ hxC]
    change ((root : ℂ) * ((x : ℂ) ^ outsideForcedCusps D * (realSeriesValue K (x : ℂ)))).re = _
    rw [show (x : ℂ) ^ outsideForcedCusps D = (t : ℂ) from (Complex.ofReal_pow _ _).symm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  have hTilt : (realSeriesValue K (x : ℂ)).re ≤ q * outer := by
    have h := realSeriesValue_keepDegrees_le D P (extraCuspThreshold D r) x y
      hx0 hxy hyC.2
    rw [outside_cusp_evaluation_real D P y hyC] at h
    exact h
  rw [hReal]
  change root * t * (realSeriesValue K (x : ℂ)).re / parent ≤ t * q * _
  calc
    _ ≤ root * t * (q * outer) / parent :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTilt (mul_nonneg hRoot ht)) hPar.le
    _ = t * q * (root * outer / parent) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hExterior D hg x y hx hy hx0 hy0) (mul_nonneg ht hq)

end WP.V5.Stage1.SublinearEnvelope
