import Papers.WP.Proof.AlgebraicGeometry.GradedProjSingleGenerator
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjProper

/-! The actual projectivization of a free rank-one module is its affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry

variable {R M : Type} [CommRing R] [AddCommMonoid M] [Module R M] (e : M ≃ₗ[R] R)

private abbrev Q := SymmetricPresentation R M
private abbrev G := symmetricPresentationGrading R M
private abbrev a := symmetricPresentationGenerator R M (e.symm 1)

local instance singleSymmetricPresentationGrading : GradedAlgebra (G (R := R) (M := M)) :=
  symmetricPresentation_gradedAlgebra R M

private theorem a_mem : a e ∈ G (R := R) (M := M) 1 := by
  rw [show G (R := R) (M := M) 1 = LinearMap.range (symmetricPresentationGenerator R M) from
    symmetricPresentation_degreeOne R M]
  exact ⟨e.symm 1, rfl⟩

private def evaluation : Q (R := R) (M := M) →ₐ[R] R :=
  (SymmetricAlgebra.lift e.toLinearMap).comp (symmetricPresentationEquiv R M).symm.toAlgHom

private theorem evaluation_generator (x : M) : evaluation e (symmetricPresentationGenerator R M x) = e x := by
  rw [← symmetricPresentationEquiv_ι]
  change (SymmetricAlgebra.lift e.toLinearMap)
    ((symmetricPresentationEquiv R M).symm (symmetricPresentationEquiv R M (SymmetricAlgebra.ι R M x))) = _
  rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

private theorem generator_mul (x : M) :
    symmetricPresentationGenerator R M x = algebraMap R (Q (R := R) (M := M)) (e x) * a e := by
  have hx : e x • e.symm 1 = x := by
    rw [← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  rw [← Algebra.smul_def, ← LinearMap.map_smul, hx]

private theorem coeff_pow_decomposition (n : ℕ) (x : Q (R := R) (M := M))
    (hx : x ∈ G (R := R) (M := M) n) :
    ∃ r : R, x = algebraMap R (Q (R := R) (M := M)) r * (a e) ^ n := by
  have hₙ : G (R := R) (M := M) n = G (R := R) (M := M) 1 ^ n :=
    polynomialQuotient_component_pow (symmetricLinearityIdeal R M) n
  rw [hₙ] at hx
  clear hₙ
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y j _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, by rw [map_add, add_mul]⟩
  | mem_mul b hb j z _ hz =>
    rw [show G (R := R) (M := M) 1 = LinearMap.range (symmetricPresentationGenerator R M) from
      symmetricPresentation_degreeOne R M] at hb
    obtain ⟨m, rfl⟩ := hb
    obtain ⟨s, rfl⟩ := hz
    refine ⟨e m * s, ?_⟩
    rw [generator_mul, map_mul, pow_succ]
    ring

private theorem evaluate_coeff_pow (r : R) (n : ℕ) :
    evaluation e (algebraMap R (Q (R := R) (M := M)) r * (a e) ^ n) = r := by
  rw [map_mul, (evaluation e).commutes, map_pow, evaluation_generator, e.apply_symm_apply, one_pow, mul_one]
  rfl

include e in
/-- If the original module is identified with a line by a linear equivalence,
its intrinsic projective morphism is the original base isomorphism. -/
theorem intrinsicSymmetricProj_toBase_isIso_of_rankOne :
    IsIso (intrinsicSymmetricProj_toBase R M) := by
  change IsIso (gradedProjToCoefficients (G (R := R) (M := M)))
  apply gradedProjToCoefficients_isIso_of_single_generator (G (R := R) (M := M)) (a_mem e)
  · rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro n hn x hx
    obtain ⟨r, rfl⟩ := coeff_pow_decomposition e n x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · exact symmetricPresentation_degreeZero_bijective R M
  · intro n
    let c := homogeneousAwayTransition (G (R := R) (M := M)) (a_mem e) 0 n (Nat.zero_le n)
    have h₀ := symmetricPresentation_degreeZero_bijective R M
    constructor
    · intro x y hxy
      obtain ⟨r, rfl⟩ := h₀.2 x
      obtain ⟨s, rfl⟩ := h₀.2 y
      change c (algebraMap R _ r) = c (algebraMap R _ s) at hxy
      have hVal := congrArg (fun x : G (R := R) (M := M) n => evaluation e x.val) hxy
      change evaluation e (algebraMap R (Q (R := R) (M := M)) r * (a e) ^ (n - 0)) =
        evaluation e (algebraMap R (Q (R := R) (M := M)) s * (a e) ^ (n - 0)) at hVal
      rw [evaluate_coeff_pow, evaluate_coeff_pow] at hVal
      rw [hVal]
    · intro x
      obtain ⟨r, hr⟩ := coeff_pow_decomposition e n x.val x.property
      refine ⟨algebraMap R _ r, Subtype.ext ?_⟩
      change algebraMap R (Q (R := R) (M := M)) r * (a e) ^ (n - 0) = x.val
      simpa only [Nat.sub_zero] using hr.symm

end WP.AlgebraicGeometry
