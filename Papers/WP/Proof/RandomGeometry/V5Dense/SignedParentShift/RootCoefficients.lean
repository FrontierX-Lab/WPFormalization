import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.Signed
import Papers.WP.Proof.Analysis.DarbouxCoefficient

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SignedParentShift
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology

/-- Literal one-mark root coefficient, including inherited cusp count a0=0. -/
theorem one_mark_root_coefficient (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (a0 : ℕ) :
    Tendsto (fun g =>
      realCoeff (iteratedDeriv 1 (Phi P g)) (n g-a0) /
        (primitiveSaddleX g (n g) ^ ((a0 : ℤ)-1) *
          realCoeff (iteratedDeriv 1 (Phi P g)) (n g-1))) atTop (𝓝 1) := by
  apply (fixed_signed_shift P n hn ((a0 : ℤ)-1)).congr'
  filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop (a0+1)] with g hng
  have hi : (((n g-1 : ℕ) : ℤ)-((a0 : ℤ)-1)).toNat = n g-a0 := by omega
  simp only [signedParentRatio,hi]

/-- Exact derivative coefficient relation, before any limiting operation. -/
theorem two_mark_coefficient_exact (P : PsiTheory) (g j : ℕ) :
    realCoeff (iteratedDeriv 2 (Phi P g)) j =
      ((j : ℝ)+1)*realCoeff (iteratedDeriv 1 (Phi P g)) (j+1) := by
  simpa only [show 2=1+1 from rfl,iteratedDeriv_succ] using
    Analysis.realCoeff_derivative_exact (iteratedDeriv 1 (Phi P g)) j

theorem root_index_ratio_tendsto_one (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (a0 : ℕ) :
    Tendsto (fun g => (((n g-a0 : ℕ) : ℝ)+1)/(n g : ℝ)) atTop (𝓝 1) := by
  have hnr : Tendsto (fun g => (n g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hn
  have ht := (hnr.const_div_atTop ((a0 : ℝ)-1)).neg.add_const 1
  simp only [neg_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop (a0+1)] with g hng
  rw [Nat.cast_sub (by omega : a0 ≤ n g)]
  have hne : (n g : ℝ) ≠ 0 := by exact_mod_cast (by omega : n g ≠ 0)
  field_simp
  ring

/-- Literal two-mark root coefficient with exactly n*x^(a0-2), at the
same computed parent saddle and in the full diverging-genus dense regime.
The a0=0 and a0=1 forward coefficient cases are included. -/
theorem two_mark_root_coefficient (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (a0 : ℕ) :
    Tendsto (fun g =>
      realCoeff (iteratedDeriv 2 (Phi P g)) (n g-a0) /
        ((n g : ℝ)*primitiveSaddleX g (n g) ^ ((a0 : ℤ)-2) *
          realCoeff (iteratedDeriv 1 (Phi P g)) (n g-1))) atTop (𝓝 1) := by
  have ht := (root_index_ratio_tendsto_one n (dense_cusps_tendsto n hn) a0).mul
    (fixed_signed_shift P n hn ((a0 : ℤ)-2))
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop (a0+1)] with g hng
  have hi : (((n g-1 : ℕ) : ℤ)-((a0 : ℤ)-2)).toNat = n g-a0+1 := by omega
  rw [two_mark_coefficient_exact]
  simp only [signedParentRatio,hi]
  ring

end WP.V5.Stage1.SignedParentShift
