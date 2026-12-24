import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleDualDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark

/-! A pole detected on the geometric closed fibre generates the marking
quotient of the ideal dual on the entire original affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

section Algebra

variable {A R D : Type} [CommRing A] [CommRing R] [CommRing D] (I : Ideal A)
    (τ : Module.Dual A I) (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)

/-- A trivialization of the marking quotient gives a decomposition with
an arbitrary lift of its coefficient and a chosen representative of 1. -/
private theorem decompose (η : Module.Dual A I)
    (hη : e (idealDualCanonicalQuotient I η) = 1) (u : A)
    (hu : Ideal.Quotient.mk I u = e (idealDualCanonicalQuotient I τ)) :
    ∃ r, τ = idealDualCoefficientInclusion I r + u • η := by
  have h : idealDualCanonicalQuotient I (τ - u • η) = 0 := by
    apply e.injective
    rw [map_sub, map_smulₛₗ, map_sub, map_smul, hη, hu, smul_eq_mul, mul_one, sub_self,
      map_zero]
  change Submodule.Quotient.mk (τ - u • η) = (0 : IdealDualCoefficientCokernel I) at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨r,hr⟩ := h
  exact ⟨r, (sub_eq_iff_eq_add.mp hr.symm)⟩

/-- A pole which is not scalar on a special fibre has a unit class on
the original quotient line, even when the base ring has nilpotents. -/
theorem actualIdealDual_unit_of_nonScalar (ρ : R →+* A)
    (hρ : Function.Surjective ((Ideal.Quotient.mk I).comp ρ)) (π : A →+* D)
    (hπ : ∀ r, ¬ IsUnit r → π (ρ r) = 0)
    (hτ : ∀ r : A, ∃ a, π (τ a - r * a.val) ≠ 0) :
    IsUnit (e (idealDualCanonicalQuotient I τ)) := by
  obtain ⟨η,hη⟩ := (e.surjective.comp (idealDualCanonicalQuotient_surjective I)) 1
  obtain ⟨u,hu⟩ := hρ (e (idealDualCanonicalQuotient I τ))
  obtain ⟨r,hr⟩ := decompose I τ e η hη (ρ u) hu
  have h : IsUnit u := by
    by_contra h
    obtain ⟨a,ha⟩ := hτ r
    apply ha
    rw [hr]
    change π (r * a.val + ρ u * η a - r * a.val) = 0
    rw [add_sub_cancel_left, map_mul, hπ u h, zero_mul]
  rw [← hu]
  exact h.map _

/-- The coefficient inclusion and a primitive pole generate every
actual dual functional, with coefficients in the original affine ring. -/
theorem actualIdealDual_generated_by_pole (h : IsUnit (e (idealDualCanonicalQuotient I τ)))
    (η : Module.Dual A I) :
    ∃ r u : A, η = idealDualCoefficientInclusion I r + u • τ := by
  let v := h.unit
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective
    (e (idealDualCanonicalQuotient I η) * v.inv)
  have he : idealDualCanonicalQuotient I (η - u • τ) = 0 := by
    apply e.injective
    rw [map_sub, map_smulₛₗ, map_sub, map_smul, hu, smul_eq_mul, mul_assoc,
      show v.inv * e (idealDualCanonicalQuotient I τ) = 1 from v.inv_val,
      mul_one, sub_self, map_zero]
  change Submodule.Quotient.mk (η - u • τ) = (0 : IdealDualCoefficientCokernel I) at he
  rw [Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨r,hr⟩ := he
  exact ⟨r,u,sub_eq_iff_eq_add.mp hr.symm⟩

end Algebra

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {Y Z : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ Y) [IsClosedImmersion σ]
    (B : Y.affineOpens)

private abbrev I := σ.ker.ideal B
private abbrev A := Γ(Y,B.val)

private theorem ground_surjective (hσ : σ ≫ q = 𝟙 _) (hB : σ ⁻¹ᵁ B.val = ⊤) :
    Function.Surjective ((Ideal.Quotient.mk (I σ B)).comp (affineGroundConstants q B.val).hom) := by
  let t := actualMarkedOpenEvaluation σ B.val hB.ge
  have he : I σ B = RingHom.ker t := by
    rw [I, σ.ker_apply]
    unfold t actualMarkedOpenEvaluation
    have hi : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    rw [CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hi]
    unfold Scheme.Hom.appLE
    rw [CommRingCat.hom_comp]
    let e := (eqToIso hB).op
    have he' : (homOfLE hB.ge).op = e.inv := Subsingleton.elim _ _
    rw [he']
    apply (RingHom.ker_comp_of_injective _ _).symm
    exact (ConcreteCategory.bijective_of_isIso
      ((Spec (CommRingCat.of R)).presheaf.mapIso e).inv).1
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨t r,?_⟩
  change Ideal.Quotient.mk (I σ B) (affineGroundConstants q B.val (t r)) = _
  rw [Ideal.Quotient.eq, he, RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr (actualMarkedOpenEvaluation_ground q σ hσ B.val hB.ge _)

set_option maxHeartbeats 1600000 in
-- Ground functions have the same literal restrictions under the geometric field test.
/-- A primitive dual coefficient on a geometric closed fibre is a generator
of the original affine marking line in every trivialization. -/
theorem actualIdealDual_unit_of_geometricDetection
    (hσ : σ ≫ q = 𝟙 _) (hB : σ ⁻¹ᵁ B.val = ⊤)
    (w : Z ⟶ Y) (p : Z ⟶ Spec (CommRingCat.of K)) (hw : w ≫ q = p ≫ Spec.algebraMap R K)
    (hK : ∀ r : R, ¬ IsUnit r → algebraMap R K r = 0)
    (τ : Module.Dual (A B) (I σ B))
    (hτ : ∀ r : A B, ∃ a, w.app B.val (τ a - r * a.val) ≠ 0)
    (e : IdealDualCoefficientCokernel (I σ B) ≃ₗ[A B ⧸ I σ B] A B ⧸ I σ B) :
    IsUnit (e (idealDualCanonicalQuotient (I σ B) τ)) := by
  refine actualIdealDual_unit_of_nonScalar (I σ B) τ e (affineGroundConstants q B.val).hom
    (ground_surjective q σ B hσ hB) (w.app B.val).hom ?_ hτ
  intro r hr
  have he := ConcreteCategory.congr_hom (affineGroundConstants_app q p w hw B.val) r
  change w.app B.val (affineGroundConstants q B.val r) =
    affineGroundConstants p (w ⁻¹ᵁ B.val) (algebraMap R K r) at he
  rw [hK r hr, map_zero] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves
