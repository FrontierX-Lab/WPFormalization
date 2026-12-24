import Papers.WP.Proof.Volumes.FixedCuspDifference
import Papers.WP.Proof.Marked.ActualCuspPolynomialHierarchy
import Papers.WP.Proof.Volumes.FirstCorrection.SecondGenusZero
import Papers.WP.Proof.HigherOrder.UnmarkedVolumeProof

/-! Coefficients on the common inverse double-genus scale. -/

noncomputable section
namespace WP.HigherOrder
open PowerSeries Finset

def fixedCuspStep (P : PsiTheory) (n : ℕ) : Series :=
  (complexityShift (2 - (n : ℝ)) (formalCusp P 0 n))⁻¹

def fixedCuspSeries (P : PsiTheory) : ℕ → Series
  | 0 => complexityShift 1 (canonicalUnmarkedSeries P)
  | n + 1 => fixedCuspStep P n * fixedCuspSeries P n

private theorem fixedCuspStep_polynomial (P : PsiTheory) (j : ℕ) :
    SeriesCuspPolynomialThrough (fixedCuspStep P) j := by
  have h := (actual_formal_cusp_polynomial_hierarchy P 0 ⟨le_rfl,y₀_pos.le⟩ j).2.1
  apply series_cusp_polynomial_inverse _ _ (fun n => by simp)
  simpa only [neg_one_mul, sub_eq_add_neg] using
    series_cusp_polynomial_affine_shift _ _ 2 (-1) h

private theorem fixedCuspStep_first (P : PsiTheory) :
    ∃ p : Polynomial ℝ, p.natDegree = 1 ∧
      ∀ n : ℕ, p.eval (n : ℝ) = PowerSeries.coeff 1 (fixedCuspStep P n) := by
  let a := (-2 : ℝ) / Real.pi^2
  let b := (4 : ℝ) / Real.pi^2 - 1/2
  refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, ?_⟩
  · have ha : a ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  · intro n
    let F := complexityShift (2 - (n:ℝ)) (formalCusp P 0 n)
    have hF : constantCoeff F = 1 := by simp [F]
    have hmul := PowerSeries.inv_mul_cancel F (by rw [hF]; norm_num)
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [coeff_one_mul, hF, constantCoeff_inv, hF, inv_one, mul_one, mul_one,
      coeff_one, ite_eq_right (by decide : (1:ℕ) ≠ 0)] at h
    have h1 : PowerSeries.coeff 1 F = -((4-2*(n:ℝ))/Real.pi^2-1/2) := by
      rw [show F = complexityShift (2 - (n:ℝ)) (formalCusp P 0 n) from rfl,
        complexityShift_one, formalCusp, coeff_mk, cuspCoefficient_one P n 0 ⟨le_rfl,y₀_pos.le⟩,
        transportBeta_zero_parameter_proved]
    change _ = PowerSeries.coeff 1 F⁻¹
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C, eq_neg_of_add_eq_zero_left h, h1]
    dsimp only [a,b]
    ring

theorem fixedCuspSeries_zero (P : PsiTheory) (n : ℕ) :
    PowerSeries.coeff 0 (fixedCuspSeries P n) = 1 := by
  induction n with
  | zero =>
    have h := unmarkedCoefficient_zero P
    rw [unmarkedCoefficient,coeff_zero_eq_constantCoeff] at h
    simp [fixedCuspSeries,h]
  | succ n ih =>
    rw [coeff_zero_eq_constantCoeff] at ih
    simp [fixedCuspSeries,fixedCuspStep,ih]

private theorem fixedCuspSeries_difference (P : PsiTheory) (n j : ℕ) :
    PowerSeries.coeff (j+1) (fixedCuspSeries P (n+1)) -
      PowerSeries.coeff (j+1) (fixedCuspSeries P n) =
      ∑ i ∈ range (j+1), PowerSeries.coeff (i+1) (fixedCuspStep P n) *
        PowerSeries.coeff (j-i) (fixedCuspSeries P n) := by
  rw [fixedCuspSeries, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  have h : PowerSeries.coeff 0 (fixedCuspStep P n) = 1 := by simp [fixedCuspStep]
  simp only [h, one_mul, Nat.sub_zero, add_sub_cancel_right, Nat.add_sub_add_right]

theorem fixedCuspSeries_polynomial (P : PsiTheory) (j : ℕ) :
    ∃ q : Polynomial ℝ, q.natDegree = 2 * j ∧ q ≠ 0 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = PowerSeries.coeff j (fixedCuspSeries P n) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      refine ⟨1,by simp,one_ne_zero,?_⟩
      intro n
      rw [Polynomial.eval_one, fixedCuspSeries_zero]
    | succ j =>
      have hp (i : ℕ) := ih (j-i) (by omega)
      choose p hd hz he using hp
      have hstep (i : ℕ) : ∃ q : Polynomial ℝ, q.natDegree ≤ i+1 ∧
          ∀ n : ℕ, q.eval (n:ℝ) = PowerSeries.coeff (i+1) (fixedCuspStep P n) :=
        fixedCuspStep_polynomial P _ _ le_rfl
      choose q hb hv using hstep
      obtain ⟨r,hr,hrv⟩ := fixedCuspStep_first P
      let tail := ∑ i ∈ range j, q (i+1) * p (i+1)
      have ht : tail.natDegree ≤ 2*j := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        have hi' := mem_range.mp hi
        apply Polynomial.natDegree_mul_le.trans
        have h := hb (i+1)
        rw [hd]
        omega
      let T := r * p 0 + tail
      have hr0 : r ≠ 0 := by
        intro h
        rw [h,Polynomial.natDegree_zero] at hr
        contradiction
      have hm : (r * p 0).natDegree = 2*j+1 := by
        rw [Polynomial.natDegree_mul hr0 (hz 0), hr, hd]
        omega
      have hT : T.natDegree = 2*j+1 := by
        unfold T
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega),hm]
      have hnz : T ≠ 0 := by
        intro h
        rw [h,Polynomial.natDegree_zero] at hT
        omega
      have hD (n : ℕ) : PowerSeries.coeff (j+1) (fixedCuspSeries P (n+1)) -
          PowerSeries.coeff (j+1) (fixedCuspSeries P n) = T.eval (n:ℝ) := by
        rw [fixedCuspSeries_difference, Finset.sum_range_succ']
        simp only [T,tail,Polynomial.eval_add,Polynomial.eval_mul,
          Polynomial.eval_finsetSum,hrv,he,hv]
        rw [add_comm]
      obtain ⟨u,hu,heu⟩ := polynomial_sequence_of_exact_difference
        (fun n => PowerSeries.coeff (j+1) (fixedCuspSeries P n)) T hnz hD
      refine ⟨u,by omega,?_,heu⟩
      intro h
      rw [h,Polynomial.natDegree_zero] at hu
      omega

end WP.HigherOrder
