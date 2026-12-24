import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualEntireSpectralFundamental
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.ComputeDegree
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Fixed finite coefficient ranges make actual parameter differentiation faithful. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralParameter
open Complex Set Filter Matrix Polynomial Finset
open PainleveKapaevActual PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

lemma zeroPrimitive_coeff_zero (p : Polynomial ℂ) : (zeroPrimitive p).coeff 0 = 0 := by
  simpa only [coeff_zero_eq_eval_zero] using zeroPrimitive_eval_zero p

lemma zeroPrimitive_coeff_succ (p : Polynomial ℂ) (m : ℕ) :
    (zeroPrimitive p).coeff (m + 1) = p.coeff m / ((m + 1 : ℕ) : ℂ) := by
  have he := congrArg (fun q : Polynomial ℂ => q.coeff m) (zeroPrimitive_derivative p)
  rw [coeff_derivative] at he
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero m)).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using he

lemma zeroPrimitive_natDegree_le (p : Polynomial ℂ) :
    (zeroPrimitive p).natDegree ≤ p.natDegree + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
      rw [zeroPrimitive_coeff_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

lemma actualSpectralPolynomial_natDegree (k : ℤ) (x : ℂ) (i j : Fin 2) :
    (actualSpectralPolynomial k x i j).natDegree ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp only [actualSpectralPolynomial] <;>
    compute_degree!
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · compute_degree!
      · exact (natDegree_mul_le).trans (by simp only [← C_mul, natDegree_C, natDegree_X]; omega)
    · simp only [← C_pow, ← C_mul, ← C_add, natDegree_C]
      omega
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp only [← C_mul, natDegree_C]
      omega

/-- A fixed degree bound holds for ALL x, independent of coefficient cancellations or supports. -/
theorem picardPolynomial_natDegree (k : ℤ) (x : ℂ) :
    ∀ (n : ℕ) (i j : Fin 2), (picardPolynomial k x n i j).natDegree ≤ 3 * n := by
  intro n
  induction n with
  | zero => intro i j; fin_cases i <;> fin_cases j <;> simp [picardPolynomial]
  | succ n ih =>
      intro i j
      change (zeroPrimitive
        ((actualSpectralPolynomial k x * picardPolynomial k x n) i j)).natDegree ≤ _
      apply (zeroPrimitive_natDegree_le _).trans
      have hp : ((actualSpectralPolynomial k x * picardPolynomial k x n) i j).natDegree ≤
          2 + 3 * n := by
        change (∑ l : Fin 2, actualSpectralPolynomial k x i l *
          picardPolynomial k x n l j).natDegree ≤ _
        apply natDegree_sum_le_of_forall_le
        intro l _
        exact (natDegree_mul_le).trans
          (Nat.add_le_add (actualSpectralPolynomial_natDegree k x i l) (ih l j))
      omega

lemma actualSpectralPolynomial_coeff_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (m : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => (actualSpectralPolynomial k z i j).coeff m) x := by
  have hy := (actualKapaevY_analytic_iff k x).mpr hx
  have hv := hy.deriv
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun z => (C (-deriv (actualKapaevY k) z)).coeff m) x
    simp only [coeff_C]
    split_ifs <;> fun_prop
  · change AnalyticAt ℂ (fun z =>
      (C 2 * (Polynomial.X : Polynomial ℂ) ^ 2 +
        C (2 * actualKapaevY k z) * Polynomial.X +
        C (z + 2 * actualKapaevY k z ^ 2)).coeff m) x
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  · change AnalyticAt ℂ (fun z =>
      (C 2 * (Polynomial.X : Polynomial ℂ) - C (2 * actualKapaevY k z)).coeff m) x
    simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  · change AnalyticAt ℂ (fun z => (C (deriv (actualKapaevY k) z)).coeff m) x
    simp only [coeff_C]
    split_ifs <;> fun_prop

lemma matrixPolynomial_mul_coeff_analytic {p q : ℂ → Mat2Poly} {x : ℂ}
    (hp : ∀ m i j, AnalyticAt ℂ (fun z => (p z i j).coeff m) x)
    (hq : ∀ m i j, AnalyticAt ℂ (fun z => (q z i j).coeff m) x) (m : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => ((p z * q z) i j).coeff m) x := by
  simp only [Matrix.mul_apply, finsetSum_coeff, coeff_mul]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply Finset.analyticAt_fun_sum
  intro ab _
  exact (hp _ _ _).mul (hq _ _ _)

/-- Parameter analyticity is proved coefficientwise, before any infinite sum is differentiated. -/
theorem picardPolynomial_coeff_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∀ (n m : ℕ) (i j : Fin 2),
      AnalyticAt ℂ (fun z => (picardPolynomial k z n i j).coeff m) x := by
  intro n
  induction n with
  | zero =>
      intro m i j
      change AnalyticAt ℂ (fun _ : ℂ => ((1 : Mat2Poly) i j).coeff m) x
      exact analyticAt_const
  | succ n ih =>
      intro m i j
      have hp := matrixPolynomial_mul_coeff_analytic
        (fun m i j => actualSpectralPolynomial_coeff_analytic hx m i j) ih
      cases m with
      | zero => simpa only [picardPolynomial, polyMatPrimitive, zeroPrimitive_coeff_zero] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) x)
      | succ m =>
          simpa only [picardPolynomial, polyMatPrimitive, zeroPrimitive_coeff_succ] using
            (hp m i j).div_const (c := ((m + 1 : ℕ) : ℂ))

lemma picardTerm_fixed_range (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) (i j : Fin 2) :
    picardTerm k x n lam i j = ∑ m ∈ range (3 * n + 1),
      (picardPolynomial k x n i j).coeff m * lam ^ m := by
  change (picardPolynomial k x n i j).eval lam = _
  conv_lhs => rw [(picardPolynomial k x n i j).as_sum_range' (3 * n + 1)
    (by have h := picardPolynomial_natDegree k x n i j; omega)]
  simp only [eval_finsetSum, eval_monomial]

/-- Actual finite coefficient derivative, identified with the old Pn derivative below. -/
def picardParameterTerm (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) : Mat2 :=
  fun i j => ∑ m ∈ range (3 * n + 1),
    deriv (fun z => (picardPolynomial k z n i j).coeff m) x * lam ^ m

def picardMixedTerm (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) : Mat2 :=
  fun i j => ∑ m ∈ range (3 * n + 1),
    deriv (fun z => (picardPolynomial k z n i j).coeff m) x *
      ((m : ℂ) * lam ^ (m - 1))

lemma picardTerm_hasDerivAt_parameter {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (n : ℕ) (lam : ℂ) :
    HasDerivAt (fun z => picardTerm k z n lam) (picardParameterTerm k x n lam) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have he : (fun z => picardTerm k z n lam i j) =
      fun z => ∑ m ∈ range (3 * n + 1), (picardPolynomial k z n i j).coeff m * lam ^ m :=
    funext (fun z => picardTerm_fixed_range k z n lam i j)
  rw [he]
  exact HasDerivAt.fun_sum (fun m _ =>
    (picardPolynomial_coeff_analytic hx n m i j).differentiableAt.hasDerivAt.mul_const _)

lemma picardTerm_analytic_parameter (k : ℤ) (n : ℕ) (lam : ℂ) :
    AnalyticOnNhd ℂ (fun x => picardTerm k x n lam) (actualKapaevRegularSet k) := by
  apply DifferentiableOn.analyticOnNhd _ (actualKapaevRegularSet_isOpen k)
  intro x hx
  exact (picardTerm_hasDerivAt_parameter hx n lam).differentiableAt.differentiableWithinAt

lemma picardParameterTerm_hasDerivAt_spectral (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) :
    HasDerivAt (picardParameterTerm k x n) (picardMixedTerm k x n lam) lam := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact HasDerivAt.fun_sum (fun m _ =>
    ((hasDerivAt_pow m lam).const_mul (deriv (fun z =>
      (picardPolynomial k z n i j).coeff m) x)))

/-- Product differentiation in the ACTUAL elementwise matrix norm needs no NormedRing instance. -/
lemma mat2_hasDerivAt_mul {F G : ℂ → Mat2} {F' G' : Mat2} {z : ℂ}
    (hF : HasDerivAt F F' z) (hG : HasDerivAt G G' z) :
    HasDerivAt (fun w => F w * G w) (F' * G z + F z * G') z := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hf a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF a) b
  have hg a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG a) b
  have hh := ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))
  convert hh using 1
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.mul_def, Pi.add_def]
  · simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
    ring

lemma picardTerm_spectral_deriv_fixed_range (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) :
    deriv (picardTerm k x n) lam = fun i j => ∑ m ∈ range (3 * n + 1),
      (picardPolynomial k x n i j).coeff m * ((m : ℂ) * lam ^ (m - 1)) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have he : (fun z => picardTerm k x n z i j) =
      fun z => ∑ m ∈ range (3 * n + 1), (picardPolynomial k x n i j).coeff m * z ^ m :=
    funext (fun z => picardTerm_fixed_range k x n z i j)
  rw [he]
  exact HasDerivAt.fun_sum (fun m _ =>
    (hasDerivAt_pow m lam).const_mul ((picardPolynomial k x n i j).coeff m))

/-- Both mixed derivatives are actual finite sums on a FIXED coefficient range. -/
lemma picardTerm_spectral_deriv_hasDerivAt_parameter {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (n : ℕ) (lam : ℂ) :
    HasDerivAt (fun z => deriv (picardTerm k z n) lam) (picardMixedTerm k x n lam) x := by
  simp_rw [picardTerm_spectral_deriv_fixed_range]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact HasDerivAt.fun_sum (fun m _ =>
    (picardPolynomial_coeff_analytic hx n m i j).differentiableAt.hasDerivAt.mul_const _)

/-- The true variational equation of each original Picard polynomial follows from finite algebra. -/
theorem picardParameterTerm_succ_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (n : ℕ) (lam : ℂ) :
    HasDerivAt (picardParameterTerm k x (n + 1))
      (deriv (fun z => actualLaxA k lam z) x * picardTerm k x n lam +
        actualLaxA k lam x * picardParameterTerm k x n lam) lam := by
  have hA := (actualLaxA_hasDerivAt_x hx lam).differentiableAt.hasDerivAt
  have hP := picardTerm_hasDerivAt_parameter hx n lam
  have he : (fun z => deriv (picardTerm k z (n + 1)) lam) =
      fun z => actualLaxA k lam z * picardTerm k z n lam :=
    funext (fun z => (picardTerm_succ_hasDerivAt k z n lam).deriv)
  have hMixed := picardTerm_spectral_deriv_hasDerivAt_parameter hx (n + 1) lam
  rw [he] at hMixed
  have hD := hMixed.unique (mat2_hasDerivAt_mul hA hP)
  rw [← hD]
  exact picardParameterTerm_hasDerivAt_spectral k x (n + 1) lam

lemma picardParameterTerm_zero {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    picardParameterTerm k x 0 lam = 0 := by
  have he : (fun z => picardTerm k z 0 lam) = fun _ : ℂ => (1 : Mat2) :=
    funext (fun z => picardTerm_zero k z lam)
  have hd := (picardTerm_hasDerivAt_parameter hx 0 lam).deriv
  rw [he, deriv_const] at hd
  exact hd.symm

lemma picardParameterTerm_at_zero {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (n : ℕ) :
    picardParameterTerm k x n 0 = 0 := by
  cases n with
  | zero => exact picardParameterTerm_zero hx 0
  | succ n =>
      have he : (fun z => picardTerm k z (n + 1) 0) = fun _ : ℂ => (0 : Mat2) :=
        funext (fun z => picardTerm_succ_at_zero k z n)
      have hd := (picardTerm_hasDerivAt_parameter hx (n + 1) 0).deriv
      rw [he, deriv_const] at hd
      exact hd.symm

lemma picardParameterTerm_differentiable (k : ℤ) (x : ℂ) (n : ℕ) :
    Differentiable ℂ (picardParameterTerm k x n) :=
  fun lam => (picardParameterTerm_hasDerivAt_spectral k x n lam).differentiableAt

end WP.Analysis.PainleveSpectralParameter
