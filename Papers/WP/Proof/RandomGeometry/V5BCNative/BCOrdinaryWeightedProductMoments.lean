import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.Pi

/-! Local quadratic exponential control of a single increment gives
all absolute moments of finite independent weighted sums at their
Euclidean weight normalization. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Square-summable normalized weights stay inside the single-step
exponential window. The resulting moment bound is uniform in the
number and choice of coordinates. -/
theorem weightedProduct_abs_moment_of_local_mgf {A : Type*} [MeasurableSpace A]
    {J : Type*} [Fintype J] (μ : Measure A) [IsProbabilityMeasure μ]
    (X : A → ℝ) (hX : Measurable X) (w : J → ℝ) (hW : ∑ i, (w i) ^ 2 ≤ 1)
    (q : ℝ) (hq : 0 < q) (K : ℝ) (hK : 0 ≤ K)
    (hExp : ∀ t : ℝ, |t| ≤ q → Integrable (fun a => Real.exp (t*X a)) μ)
    (hMgf : ∀ t : ℝ, |t| ≤ q → (∫ a, Real.exp (t*X a) ∂μ) ≤ Real.exp (K*t^2))
    (p : ℕ) :
    let S (x : J → A) := ∑ i, w i * X (x i)
    let P := Measure.pi (fun _ : J => μ)
    Integrable (fun x => |S x|^p) P ∧
      (∫ x, |S x|^p ∂P) ≤ (Nat.factorial p : ℝ) / q^p * (2 * Real.exp (K*q^2)) := by
  classical
  intro S P
  have hw (i : J) : |w i| ≤ 1 := by
    have h := (Finset.single_le_sum (f := fun i => (w i)^2)
      (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i)).trans hW
    have h' : |w i|^2 ≤ (1 : ℝ)^2 := by simpa only [sq_abs,one_pow] using h
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp h'
  have hProduct (t : ℝ) (ht : |t| ≤ q) :
      Integrable (fun x => Real.exp (t*S x)) P ∧
        (∫ x, Real.exp (t*S x) ∂P) ≤ Real.exp (K*t^2) := by
    let f (i : J) (a : A) := Real.exp ((t*w i)*X a)
    have hBounds (i : J) : |t*w i| ≤ q := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)).trans (by simpa using ht)
    have hSum (x : J → A) : (∏ i, f i (x i)) = Real.exp (t*S x) := by
      rw [←Real.exp_sum]
      unfold S
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨by simpa only [hSum] using (Integrable.fintype_prod (f := f)
      (fun i => hExp _ (hBounds i))),?_⟩
    simp_rw [←hSum]
    rw [integral_fintype_prod_eq_prod f]
    calc
      _ ≤ ∏ i : J, Real.exp (K*(t*w i)^2) := by
        apply Finset.prod_le_prod₀
        · exact fun i _ => integral_nonneg fun x => (Real.exp_pos _).le
        · exact fun i _ => hMgf _ (hBounds i)
      _ = Real.exp ((K*t^2) * ∑ i, (w i)^2) := by
        rw [←Real.exp_sum,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ Real.exp (K*t^2) := by
        apply Real.exp_le_exp.mpr
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hW (mul_nonneg hK (sq_nonneg t))
  let C := (Nat.factorial p : ℝ) / q^p
  have hp : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hC : 0 ≤ C := div_nonneg hp.le (pow_nonneg hq.le _)
  have hPlus := hProduct q (by rw [abs_of_pos hq])
  have hMinus := hProduct (-q) (by rw [abs_neg,abs_of_pos hq])
  have hDomInt : Integrable (fun x => C * (Real.exp (q*S x)+Real.exp (-q*S x))) P :=
    (hPlus.1.add hMinus.1).const_mul C
  have hDom (x : J → A) :
      |S x|^p ≤ C * (Real.exp (q*S x)+Real.exp (-q*S x)) := by
    have hSmall := Real.pow_div_factorial_le_exp (q*|S x|) (mul_nonneg hq.le (abs_nonneg (S x))) p
    have hFirst : |S x|^p ≤ C * Real.exp (q*|S x|) := by
      have hEq : |S x|^p = C * ((q*|S x|)^p / (Nat.factorial p : ℝ)) := by
        dsimp only [C]
        rw [mul_pow]
        field_simp [hq.ne',hp.ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hSmall hC
    apply hFirst.trans (mul_le_mul_of_nonneg_left _ hC)
    rcases le_total 0 (S x) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg,←neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hS : Measurable S := by
    unfold S
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact measurable_const.mul (hX.comp (measurable_pi_apply i))
  have hPow : Measurable (fun x => |S x|^p) := (continuous_abs.pow p).measurable.comp hS
  have hMom : Integrable (fun x => |S x|^p) P := by
    apply hDomInt.mono' hPow.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hDom x
  refine ⟨hMom,(integral_mono hMom hDomInt hDom).trans ?_⟩
  rw [integral_const_mul,integral_add hPlus.1 hMinus.1]
  have hNeg : Real.exp (K*(-q)^2) = Real.exp (K*q^2) := by congr 1; ring
  rw [hNeg] at hMinus
  exact mul_le_mul_of_nonneg_left ((add_le_add hPlus.2 hMinus.2).trans_eq (by ring)) hC

end WP.V5.Brownian.BC.OrdinaryOffspring
