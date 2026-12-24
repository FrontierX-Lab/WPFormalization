import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOpenParameter

/-! A homogeneous frame on the actual algebra at every field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (p : Coord (weight m r) none →ₐ[ℂ] R)

attribute [local instance] standardGrading
local notation "P" => MvPolynomial Bool R
local notation "π" => Carrier.coordinates (universal_good (weight m r) none)
  (MvPolynomial.map p.toRingHom)

def primitive (j : Primitive m r) : Fibre p :=
  (π).symm (fun i => if i = j then 1 else 0)

def variableAt (i : Bool) : Fibre p := algebraMap P (Fibre p) (X i)

theorem primitive_one : primitive p none = 1 := by
  apply (π).injective
  rw [primitive, LinearEquiv.apply_symm_apply, Carrier.coord_one]

theorem primitive_mem_grade (j : Primitive m r) : primitive p j ∈ grade p (weight m r j) := by
  rw [grade_iff]
  intro i
  simp only [primitive, LinearEquiv.apply_symm_apply]
  split
  · next h =>
      subst i
      rw [Shift, Nat.sub_self]
      exact ⟨isHomogeneous_one _ _, by omega⟩
  · exact Shift.zero _ _

theorem variableAt_mem (i : Bool) : variableAt p i ∈ grade p 1 := by
  rw [grade_iff, variableAt, Carrier.coord_scalar]
  intro j
  dsimp only
  split
  · next h =>
      subst j
      exact ⟨isHomogeneous_X R i, by simp [weight]⟩
  · exact Shift.zero _ _

theorem term_eq_basis (n : ℕ) (z : Monomial (weight m r) n) :
    (pieceBasis p n z).val =
      primitive p z.val.1 * variableAt p false ^ z.val.2 *
        variableAt p true ^ (n - (weight m r z.val.1 + z.val.2)) := by
  have h : Transport.fullBasis p ⟨n,z⟩ = (pieceBasis p n z).val :=
    congrFun (DirectSum.IsInternal.collectedBasis_coe
      (DirectSum.Decomposition.isInternal _) (pieceBasis p)) ⟨n,z⟩
  rw [← h, Transport.fullBasis_apply, mul_assoc, variableAt, variableAt, ← map_pow,
    ← map_pow, ← map_mul, mul_comm, ← Algebra.smul_def]
  apply (π).injective
  rw [map_smul, primitive, LinearEquiv.apply_symm_apply, homogeneousTerm,
    LinearEquiv.apply_symm_apply]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, map_one]
  split <;> simp

variable {K : Type} [Field K] [Algebra ℂ K] (a : Coord (weight m r) none →ₐ[ℂ] K)

def standardFrame :
    Frame K (grade a) (variableAt a false) (variableAt a true) (weight m r) none where
  v := primitive a
  unit := primitive_one a
  degree_zero := rfl
  zero_unique := by
    rintro (_ | (_ | _)) h <;> simp [weight] at *
  degree := by
    rintro (_ | (_ | _)) <;> simp [weight]
  mem := primitive_mem_grade a
  basis := pieceBasis a
  apply := term_eq_basis a


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
