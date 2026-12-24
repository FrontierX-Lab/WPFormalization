import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleDualGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjectiveEvaluation

/-! A generating evaluation whose coefficient vanishes and whose pole is
one specializes to the canonical quotient marking as a scheme morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (I : Ideal A) (τ : Module.Dual A I)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))

include hu

set_option maxHeartbeats 1400000 in
-- Evaluate both of the original projective lines over the closed quotient ring.
/-- On any closed test where the coefficient vanishes and the normalized
pole is one, the projective map is the original quotient marking. -/
theorem actualIdealDualPole_specialization
    (φ : A →+* B) (l : Module.Dual A I →ₛₗ[φ] B)
    (hl : Submodule.span B (Set.range l) = ⊤)
    (f : B →+* C) (γ : (A ⧸ I) →+* C)
    (hf : f.comp φ = γ.comp (Ideal.Quotient.mk I))
    (hc : ∀ r, f (l (idealDualCoefficientInclusion I r)) = 0)
    (hp : f (l τ) = 1) :
    Spec.map (CommRingCat.ofHom f) ≫
        actualSymmetricProjEvaluation φ l hl (LinearEquiv.refl B B) =
      Spec.map (CommRingCat.ofHom γ) ≫ idealDualCanonicalMark I e := by
  let g := f.comp φ
  let k : Module.Dual A I →ₛₗ[g] C := {
    toFun := fun η => f (l η)
    map_add' := by intro x y; rw [map_add,map_add]
    map_smul' := by intro a x; rw [map_smulₛₗ, smul_eq_mul, map_mul]; rfl }
  have hk := actualEvaluation_span_of_unit g k τ
    (show IsUnit (f (l τ)) by rw [hp]; exact isUnit_one)
  let q := idealDualCanonicalQuotient I
  have hq : Submodule.span (A ⧸ I) (Set.range q) = ⊤ := by
    rw [Set.range_eq_univ.mpr (idealDualCanonicalQuotient_surjective I), Submodule.span_univ]
  let t : IdealDualCoefficientCokernel I →ₛₗ[γ] C := {
    toFun := fun x => γ (e x * hu.unit.inv)
    map_add' := by intro x y; rw [map_add,add_mul,map_add]
    map_smul' := by
      intro a x
      rw [map_smul, smul_eq_mul, mul_assoc, map_mul, smul_eq_mul] }
  have ht : t (q τ) = 1 := by
    change γ (e (idealDualCanonicalQuotient I τ) * hu.unit.inv) = 1
    rw [show e (idealDualCanonicalQuotient I τ) * hu.unit.inv = 1 from hu.unit.val_inv, map_one]
  have hspan := actualEvaluation_span_of_unit γ t (q τ) (ht.symm ▸ isUnit_one)
  have h (η : Module.Dual A I) : k η = t (q η) := by
    obtain ⟨r,u,rfl⟩ := actualIdealDual_generated_by_pole I τ e hu η
    have hz : q (idealDualCoefficientInclusion I r) = 0 := by
      change Submodule.Quotient.mk (idealDualCoefficientInclusion I r) =
        (0 : IdealDualCoefficientCokernel I)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨r,rfl⟩
    change f (l _) = _
    rw [map_add, map_smulₛₗ, map_add, hc, zero_add, smul_eq_mul, map_mul, hp, mul_one,
      map_add, hz, zero_add, map_smulₛₗ, map_smulₛₗ, ht, smul_eq_mul, mul_one]
    exact RingHom.congr_fun hf u
  have h₁ := actualSymmetricProjEvaluation_rescale φ l hl g k hk f 1 isUnit_one rfl
    (fun _ => (mul_one _).symm)
  have h₂ := actualSymmetricProjEvaluation_change _ q hq e g k hk (LinearEquiv.refl C C)
    γ t hspan hf h
  exact h₁.symm.trans h₂

end WP.AlgebraicGeometry.MarkedCurves
