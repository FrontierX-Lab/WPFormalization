import Papers.WP.Proof.AlgebraicGeometry.FlatIdealAndDualBaseChange

/-! The original coefficient inclusion into an actual ideal dual and its
canonical quotient, with exact flat-change compatibility. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The original coefficients act on the ideal by the literal multiplication pairing. -/
def idealDualCoefficientInclusion : R →ₗ[R] Module.Dual R I :=
  LinearMap.toSpanSingleton R (Module.Dual R I) I.subtype

/-- The canonical quotient used to define the new marking line. -/
abbrev IdealDualCoefficientCokernel := (Module.Dual R I) ⧸ (idealDualCoefficientInclusion I).range

/-- Each original ideal element annihilates the canonical quotient of the ideal dual. -/
theorem idealDualCoefficientCokernel_smul_zero (a : I) (F : IdealDualCoefficientCokernel I) :
    (a : R) • F = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  change Submodule.Quotient.mk ((a : R) • f) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨f a, ?_⟩
  ext z
  change f a * z.val = a.val * f z
  have h : (z : R) • a = (a : R) • z := Subtype.ext (mul_comm _ _)
  exact (f.map_smul (z : R) a).symm.trans
    ((congrArg f h).trans (f.map_smul (a : R) z)) |> fun h => by rwa [smul_eq_mul, mul_comm z.val] at h

variable {S : Type*} [CommRing S] [Algebra R S] [Module.Flat R S] [Module.FinitePresentation R I]

/-- Actual flat scalar extension transports the canonical coefficient inclusion
in the ideal dual by the literal coefficient ring homomorphism. -/
theorem flatIdealDualBaseChange_coefficientInclusion (s : S) (r : R) :
    flatIdealDualBaseChange I (s ⊗ₜ[R] idealDualCoefficientInclusion I r) =
      idealDualCoefficientInclusion (I.map (algebraMap R S)) (s * algebraMap R S r) := by
  ext z
  obtain ⟨t, rfl⟩ := (flatIdealBaseChange (S := S) I).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul d x =>
    have h : d ⊗ₜ[R] x = d • ((1 : S) ⊗ₜ[R] x) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, map_smul]
    apply congrArg (d • ·)
    rw [flatIdealDualBaseChange_tmul]
    change s * algebraMap R S (r * x.val) = (s * algebraMap R S r) *
      ((flatIdealBaseChange I ((1 : S) ⊗ₜ[R] x)) : S)
    rw [flatIdealBaseChange_tmul, mul_one, map_mul, mul_assoc]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

end WP.AlgebraicGeometry
