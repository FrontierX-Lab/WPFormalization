import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVPairs

/-! Group both genus levels in the bilinear KdV term. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def rawJetB (P : PsiTheory) (g n : ℕ) := normalized P g [n,0] 0

def rawJetC (P : PsiTheory) (g n : ℕ) := normalized P g [n,0,0] 0

def rawJetD (P : PsiTheory) (g n : ℕ) :=
  12 * rawJetB P g (n + 1) - 8 * normalized P g [n,1] 0 +
    if g = 0 then 0 else 2 * normalized P (g - 1) [n,0,0,0] 0

def jetTerm (P : PsiTheory) (g n m : ℕ) :=
  ∑ j ∈ Finset.range (g + 1), rawJetD P j n * rawJetB P (g - j) m

theorem timeValue_num (M : ℕ) (n : ℕ) [n.AtLeastTwo] (f : TimeSeries) :
    timeValue M (ofNat(n) * f) = (ofNat(n) : ℝ) * timeValue M f :=
  timeValue_const M n f

theorem timeValue_term (P : PsiTheory) (n m : ℕ) {g M : ℕ}
    (h : n + m + M + 3 = 3 * g) :
    timeValue M (timeD12 n * timeB m) = jetTerm P g n m := by
  have he : g = g - 1 + 1 := by omega
  have hz :
      (∑ j ∈ Finset.range (g + 1),
        (if j = 0 then (0 : ℝ) else 2 * normalized P (j - 1) [n,0,0,0] 0) *
          rawJetB P (g - j) m) =
      2 * ∑ j ∈ Finset.range (g - 1 + 1),
        normalized P j [n,0,0,0] 0 * normalized P (g - 1 - j) [m,0] 0 := by
    conv_lhs => rw [he, Finset.sum_range_succ']
    simp only [rawJetB, Nat.succ_ne_zero, ite_false, ite_true, Nat.add_sub_cancel,
      Nat.add_sub_add_right, zero_mul, add_zero, Finset.mul_sum, mul_assoc]
  rw [timeD12, add_mul, sub_mul, mul_assoc, mul_assoc, mul_assoc]
  simp only [timeValue_add, timeValue_sub, timeValue_num, timeValue_BB P n m h,
    timeValue_HB P n m h, timeValue_DB P n m h, jetTerm, rawJetD, add_mul,
    Finset.sum_add_distrib, hz]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, rawJetB, mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
