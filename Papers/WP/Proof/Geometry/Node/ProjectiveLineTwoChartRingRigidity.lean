import Papers.WP.Proof.Geometry.Node.LaurentMatchingConstants
import Mathlib.Algebra.Polynomial.Div

/-! For the two actual polynomial charts of the projective line,
the Laurent overlap and the three marked evaluations force both
coordinate automorphisms to be the identity over any coefficient ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial LaurentPolynomial

namespace WP.Geometry.LaurentMatching

variable {R : Type*} [CommRing R]

private theorem coordinate_is_variable_mul_unit
    (a : R[X] ≃ₐ[R] R[X]) (ha : (a X).eval 0 = 0) :
    ∃ u : R[X]ˣ, a X = X * u.val := by
  have h : (Polynomial.aeval (0 : R)).comp a.toAlgHom = Polynomial.aeval (0 : R) := by
    apply Polynomial.algHom_ext
    simpa using ha
  have hinv : (a.symm X).eval 0 = 0 := by
    have he := AlgHom.congr_fun h (a.symm X)
    have hp : (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R) X =
        (Polynomial.aeval (0 : R)) (a.symm X) := by
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply]
        using he
    rw [Polynomial.aeval_X] at hp
    have hEval p : (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R) p = p.eval 0 :=
      congrArg (fun f : R[X] →+* R => f p) (Polynomial.coe_aeval_eq_evalRingHom 0)
    rw [hEval] at hp
    exact hp.symm
  have hdiv : X ∣ a X := Polynomial.X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans ha)
  have hdivInv : X ∣ a.symm X :=
    Polynomial.X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hinv)
  obtain ⟨u,hu⟩ := hdiv
  obtain ⟨v,hv⟩ := hdivInv
  have he : X * 1 = X * (u * a v) := by
    simpa [map_mul,hu,mul_assoc] using congrArg a hv
  have huv : u * a v = 1 := by
    symm
    ext n
    have h₀ := congrArg (fun p : R[X] => p.coeff (n+1)) he
    simpa only [Polynomial.coeff_X_mul] using h₀
  obtain ⟨w,rfl⟩ := isUnit_iff_exists_inv.mpr ⟨a v,huv⟩
  exact ⟨w,hu⟩

/-- The literal reciprocal-coordinate match together with the original
marked evaluations at zero, infinity, and one is rigid even over
coefficient rings with zero divisors or nilpotents. -/
theorem polynomial_charts_rigid_over_ring (a b : R[X] ≃ₐ[R] R[X])
    (ha₀ : (a X).eval 0 = 0) (hb₀ : (b X).eval 0 = 0) (ha₁ : (a X).eval 1 = 1)
    (hOverlap : (a X).toLaurent * LaurentPolynomial.invert ((b X).toLaurent) = 1) :
    a = AlgEquiv.refl ∧ b = AlgEquiv.refl := by
  obtain ⟨u,hu⟩ := coordinate_is_variable_mul_unit a ha₀
  obtain ⟨v,hv⟩ := coordinate_is_variable_mul_unit b hb₀
  have hU : u.val.toLaurent * LaurentPolynomial.invert (v.val.toLaurent) = 1 := by
    rw [hu,hv,map_mul,map_mul,map_mul,Polynomial.toLaurent_X,invert_T] at hOverlap
    rw [show (T (1 : ℤ) : R[T;T⁻¹]) * u.val.toLaurent *
        (T (-(1 : ℤ)) * LaurentPolynomial.invert v.val.toLaurent) =
          (T 1 * T (-1)) * (u.val.toLaurent * LaurentPolynomial.invert v.val.toLaurent) by ring,
      ← T_add,show (1 : ℤ) + -1 = 0 from by decide,T_zero,one_mul] at hOverlap
    exact hOverlap
  have hm : LaurentPolynomial.invert (v.val.toLaurent) = u.inv.toLaurent := by
    have h := congrArg (u.inv.toLaurent * ·) hU
    rw [← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul,mul_one] at h
    exact h
  obtain ⟨c,⟨hvC,huC⟩,_⟩ := existsUnique_constants v.val u.inv hm
  have hU₁ : u.val.eval 1 = 1 := by simpa [hu] using ha₁
  have hc : c = 1 := by
    have h := congrArg (Polynomial.eval 1) u.val_inv
    change Polynomial.eval 1 (u.val * u.inv) = Polynomial.eval 1 (1 : R[X]) at h
    rwa [eval_mul, hU₁, huC, eval_C, eval_one, one_mul] at h
  have hInv : u.inv = 1 := by simpa [hc] using huC
  have hVal : (u.val : R[X]) = 1 := by
    have h : u.val * u.inv = (1 : R[X]) := u.val_inv
    rwa [hInv,mul_one] at h
  constructor
  · apply AlgEquiv.coe_toAlgHom_injective
    apply Polynomial.algHom_ext
    simp [hu,hVal]
  · apply AlgEquiv.coe_toAlgHom_injective
    apply Polynomial.algHom_ext
    simp [hv,hvC,hc]

end WP.Geometry.LaurentMatching
