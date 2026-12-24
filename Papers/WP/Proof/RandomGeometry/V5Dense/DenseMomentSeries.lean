import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentTwo
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries
import Papers.WP.Proof.Analysis.TaylorReality

/-! The actual M2 generating function. No spectral/coefficient-law variance
is substituted for the original size-biased cap moment. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount

/-- Exact derivative-coefficient relation for the genuine Phi series. -/
theorem realCoeff_iterated_succ (P : PsiTheory) (g p j : ℕ) :
    realCoeff (iteratedDeriv (p+1) (Phi P g)) j =
      ((j : ℝ)+1)*realCoeff (iteratedDeriv p (Phi P g)) (j+1) := by
  have he := congrArg (fun q : PowerSeries ℝ => PowerSeries.coeff j q)
    (Analysis.realTaylor_deriv (iteratedDeriv p (Phi P g)))
  simpa only [iteratedDeriv_succ,Analysis.realTaylor_coeff,PowerSeries.coeff_derivative,
    Nat.cast_add,Nat.cast_one,mul_comm] using he

/-- Actual genus-zero marked derivative series at every interior x. -/
theorem planar_marked_hasSum (P : PsiTheory) (p : ℕ) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P 0)) j*x^j) (markedF P 0 p x) := by
  have hn : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have ha (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (iteratedDeriv p (Phi P 0)) z := by
    simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P 0 z hz).iterated_deriv p
  have hs := Complex.reCLM.hasSum (PositiveConvolution.analytic_ball_hasSum _ xCritical
    Analysis.xCritical_pos_parameter ha (x : ℂ) hn)
  change HasSum (fun j => (coeff (iteratedDeriv p (Phi P 0)) j*(x : ℂ)^j).re)
    (markedF P 0 p x) at hs
  convert hs using 1
  funext j
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,realCoeff]

/-- Removing the genuinely zero unstable coefficients, with the exact
power of x retained. -/
theorem planar_marked_shift_hasSum (P : PsiTheory) (p s : ℕ) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hzero : ∀ j < s, realCoeff (iteratedDeriv p (Phi P 0)) j=0) :
    HasSum (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P 0)) (j+s)*x^j)
      (markedF P 0 p x/x^s) := by
  have hz : (∑ j ∈ Finset.range s, realCoeff (iteratedDeriv p (Phi P 0)) j*x^j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.mp hj),zero_mul]
  have hs := (hasSum_nat_add_iff' s).mpr (planar_marked_hasSum P p x ⟨hx.1.le,hx.2⟩)
  rw [hz,sub_zero] at hs
  have ht := hs.div_const (x^s)
  convert ht using 1
  funext j
  rw [pow_add]
  field_simp [hx.1.ne']

theorem planar_first_small_zero (P : PsiTheory) (j : ℕ) (hj : j < 2) :
    realCoeff (iteratedDeriv 1 (Phi P 0)) j=0 := by
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl|rfl
  all_goals
    simp only [realCoeff,coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
      PositiveConvolution.Phi_iteratedDeriv_zero]
    norm_num [shifted,Stable]

theorem planar_second_zero (P : PsiTheory) :
    realCoeff (iteratedDeriv 2 (Phi P 0)) 0=0 := by
  simp only [realCoeff,coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
    PositiveConvolution.Phi_iteratedDeriv_zero]
  norm_num [shifted,Stable]

/-- Exact identity M2=2 Phi0'''−2 Phi0''/x+2 Phi0'/x² with the
original w_k=2*primitivePlanarWeight(k)*x^(k-2) normalization. -/
theorem momentTwo_generating_identity (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    areaMoment P 2 x =
      2*markedF P 0 3 x - 2*markedF P 0 2 x/x + 2*markedF P 0 1 x/x^2 := by
  have h1 := planar_marked_shift_hasSum P 1 2 x hx (planar_first_small_zero P)
  have h2 := planar_marked_shift_hasSum P 2 1 x hx (by
    intro j hj
    have he : j=0 := by omega
    rw [he]
    exact planar_second_zero P)
  have h3 := planar_marked_hasSum P 3 x ⟨hx.1.le,hx.2⟩
  have hs := ((h3.sub h2).add h1).mul_left 2
  have hcoeff (j : ℕ) :
      2*(realCoeff (iteratedDeriv 3 (Phi P 0)) j*x^j -
        realCoeff (iteratedDeriv 2 (Phi P 0)) (j+1)*x^j +
        realCoeff (iteratedDeriv 1 (Phi P 0)) (j+2)*x^j) =
      ((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) x := by
    rw [show (3 : ℕ)=2+1 by rfl,realCoeff_iterated_succ,
      show (2 : ℕ)=1+1 by rfl,realCoeff_iterated_succ P 0 1 (j+1),
      general_planar_type_weight_add_two]
    have hw : primitivePlanarWeight P (j+2) = realCoeff (iteratedDeriv 1 (Phi P 0)) (j+2) := by
      have he := general_planar_type_coefficient P (j+2)
      rw [general_planar_type_weight_add_two] at he
      simp only [one_pow,mul_one] at he
      linarith
    rw [hw]
    simp only [Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    ring
  have ht : HasSum (fun j : ℕ => ((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) x)
      (2*(markedF P 0 3 x-markedF P 0 2 x/x^1+markedF P 0 1 x/x^2)) := by
    convert hs using 1
    funext j
    exact (hcoeff j).symm
  rw [areaMoment_two_eq,ht.tsum_eq]
  simp only [pow_one]
  ring

#print axioms realCoeff_iterated_succ
#print axioms planar_marked_hasSum
#print axioms planar_marked_shift_hasSum
#print axioms planar_first_small_zero
#print axioms planar_second_zero
#print axioms momentTwo_generating_identity
end WP.V5.DenseM2
