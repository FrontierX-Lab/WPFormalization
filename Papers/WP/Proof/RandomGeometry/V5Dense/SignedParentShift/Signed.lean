import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.Forward

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SignedParentShift
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology

/-- A literal fixed signed coefficient shift. Positive s moves backward;
negative s moves forward. The index is eventually nonnegative in our theorem. -/
def signedParentRatio (P : PsiTheory) (g n : ℕ) (s : ℤ) : ℝ :=
  realCoeff (iteratedDeriv 1 (Phi P g)) (((n-1 : ℕ) : ℤ)-s).toNat /
    (primitiveSaddleX g n ^ s * realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))

theorem signedParentRatio_ofNat (P : PsiTheory) (g n q : ℕ) :
    signedParentRatio P g n (q : ℤ) = shiftedRatio P g n q := by
  have hi : (((n-1 : ℕ) : ℤ)-(q : ℤ)).toNat = n-1-q := by omega
  simp only [signedParentRatio,shiftedRatio,hi,zpow_natCast]

theorem signedParentRatio_negSucc (P : PsiTheory) (g n q : ℕ) :
    signedParentRatio P g n (Int.negSucc q) =
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1+(q+1)) * primitiveSaddleX g n ^ (q+1) /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
  have hi : (((n-1 : ℕ) : ℤ)-Int.negSucc q).toNat = n-1+(q+1) := by omega
  simp only [signedParentRatio,hi,zpow_negSucc,div_mul_eq_div_div,div_inv_eq_mul]

/-- All fixed signed shifts of the actual Phi_g' coefficient have the
parent local-limit mass throughout n/g→∞, including forward shifts. -/
theorem fixed_signed_shift (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (s : ℤ) :
    Tendsto (fun g => signedParentRatio P g (n g) s) atTop (𝓝 1) := by
  cases s with
  | ofNat q =>
    change Tendsto (fun g => signedParentRatio P g (n g) (q : ℤ)) atTop (𝓝 1)
    simpa only [signedParentRatio_ofNat] using fixed_backward_shift P n hn q
  | negSucc q =>
    simpa only [signedParentRatio_negSucc] using fixed_forward_shift P n hn (q+1)

end WP.V5.Stage1.SignedParentShift
