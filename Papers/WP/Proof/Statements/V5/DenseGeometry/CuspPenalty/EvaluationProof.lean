import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationCircle
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationParent
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set WP.RandomGeometry

/-- Complete original R.8, at the same actual Phi coefficients and saddle. -/
theorem cusp_penalty_evaluation_proved (P : PsiTheory) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) →
      ∀ h l v w : ℕ, ∀ p genera : Fin w → ℕ,
      (∀ i, 1 ≤ p i ∧ 1 ≤ complexity (genera i) (p i)) →
      1 ≤ complexity h (l + 2 * v + ∑ i, p i) →
      1 ≤ l + 2 * v + ∑ i, p i →
      g + l + v + w = h + (∑ i, genera i) + (l + 2 * v + ∑ i, p i) →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationCoefficientFactor P g n h l v w p genera theta ≤
        C * allocationSaddleValue P g n h l v w p genera theta := by
  obtain ⟨c,hc,G,hG,hparent⟩ := EvaluationBridge.parent_lower P
  refine ⟨c⁻¹,1,inv_pos.mpr hc,zero_lt_one,G,?_⟩
  intro g n hg hn h l v w p genera hp _hd hr _heuler theta _htheta
  have hg2 : 2 ≤ g := hG.trans hg
  have hn2 : 2 ≤ n := by
    have hnR : (g : ℝ) ≤ n := by simpa only [one_mul] using hn
    have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    exact_mod_cast hgR.trans hnR
  obtain ⟨hx,hσ,hpoint,hcoef⟩ := hparent g n hg hn2
  let x := primitiveSaddleX g n
  let r := l+2*v+∑i,p i
  let V := truncatedMarkedF P h r theta x * markedF P 0 1 x^l * markedF P 0 2 x^v *
    ∏i,markedF P (genera i) (p i) x
  let B := physicalP^r * allocationDivisor l v w p
  have hA := EvaluationBridge.numerator_coefficient_bound P h l v w p genera
    (fun i => (hp i).1) hr theta x hx n
  have hV : 0 ≤ V := (norm_nonneg _).trans
    (EvaluationBridge.numerator_norm_le P h l v w p genera (fun i => (hp i).1)
      hr theta x ⟨hx.1.le,hx.2⟩ 0 (by simpa only [norm_zero] using hx.1.le))
  have hF : 0 < markedF P g 1 x := markedF_positive_cusp_weight P g 1 (by omega)
    (by unfold Stable;omega) x ⟨hx.1.le,hx.2⟩
  have hP : 0 < physicalP := by unfold physicalP;positivity
  have hdiv : 0 < allocationDivisor l v w p := by unfold allocationDivisor;positivity
  have hB : 0 < B := mul_pos (pow_pos hP _) hdiv
  have hm := EvaluationBridge.coefficient_ratio_bound
    (realCoeff (allocationNumerator P h l v w p genera theta) n) V
    (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) (markedF P g 1 x)
    x (parentSigma g n) c B (n : ℝ) n (by omega) hx.1 hcoef hF hc hB
    (Nat.cast_nonneg _) hV hA (by simpa only [cuspMass] using hpoint)
  convert hm using 1 <;>
    dsimp only [allocationCoefficientFactor,allocationSaddleValue,B,V,x,r] <;> ring

end WP.V5.DenseGeometry
