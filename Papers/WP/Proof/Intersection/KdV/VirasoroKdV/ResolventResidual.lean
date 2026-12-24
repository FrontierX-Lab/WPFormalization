import Papers.WP.Proof.Intersection.FullString

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Separating the two endpoints of an ordered convolution. -/
theorem sum_fin_convolution_endpoints {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℕ → A) (n : ℕ) :
    (∑ i : Fin (n+2), f i (n+1-i)) =
      f 0 (n+1) + f (n+1) 0 + ∑ i : Fin n, f (i+1) (n-i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc,
    Nat.add_sub_add_right, Nat.sub_self]
  ac_rfl

/-- The all-order polynomial remainder in Buryak, arXiv:1409.3888v2,
Appendix A, Lemma A.1, multiplied by `2^(n+4)` and expressed in the
unnormalized resolvent coefficients. No differential equation is assumed. -/
def resolventVirasoroResidual (n : ℕ) : Jet :=
  16*X 0*resolventCoefficient (n+1) +
  2*((dx : Jet → Jet)^[2] (resolventCoefficient (n+1))) -
  8*resolventCoefficient (n+2) +
  8*X 0*(∑ i : Fin n, resolventCoefficient (i+1)*resolventCoefficient (n-i)) +
  2*(∑ i : Fin n, resolventCoefficient (i+1)*
    ((dx : Jet → Jet)^[2] (resolventCoefficient (n-i)))) -
  (∑ i : Fin n, dx (resolventCoefficient (i+1))*dx (resolventCoefficient (n-i))) -
  4*(∑ i : Fin (n+1), resolventCoefficient (i+1)*resolventCoefficient (n+1-i))

/-- The uniform Virasoro remainder is exactly a coefficient of the constructed
quadratic resolvent identity, hence it vanishes for every natural index. -/
theorem resolventVirasoroResidual_eq_zero (n : ℕ) : resolventVirasoroResidual n = 0 := by
  have h := resolventCoefficient.eq_2 (n+1)
  rw [sum_fin_convolution_endpoints (fun a b => resolventCoefficient a * resolventCoefficient b) n,
    sum_fin_convolution_endpoints (fun a b => resolventCoefficient a *
      (dx : Jet → Jet)^[2] (resolventCoefficient b)) n,
    sum_fin_convolution_endpoints (fun a b => dx (resolventCoefficient a) *
      dx (resolventCoefficient b)) n] at h
  simp only [resolventCoefficient_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Derivation.map_one_eq_zero, map_zero, one_mul, mul_one,
    mul_zero, zero_mul, add_zero, zero_add] at h
  apply MvPolynomial.funext
  intro x
  have he := congrArg (eval x) h
  simp only [resolventVirasoroResidual, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_add, map_sub, map_mul, map_ofNat,
    eval_C, map_zero] at he ⊢
  linear_combination -8*he

end WP.Analysis.DifferentialPolynomials
