import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinAffineCriterion
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleChartLiftAtPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodalChart
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! Flat affine lifts on an étale neighbourhood of each point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing

def LocalAffineLifting : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ {X : Scheme.{0}} [IsAffine X] (q : X ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {x})))
        [Flat q] [LocallyOfFiniteType q], HasActualNodalFieldFibres q →
        ∀ z : X, ∃ (V Z : Scheme.{0}) (j : V ⟶ X) (v : V)
          (p : Z ⟶ Spec (CommRingCat.of A)) (i : V ⟶ Z),
          j v = z ∧ Etale j ∧ IsAffine V ∧ IsAffine Z ∧ Flat p ∧
          IsPullback i (j ≫ q) p (sp (Ideal.Quotient.mk (Ideal.span {x})))

namespace AffineLift

variable {S T X Y : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]

def At (u : S ⟶ T) (q : X ⟶ S) (x : X) : Prop :=
  ∃ (V Z : Scheme.{0}) (j : V ⟶ X) (v : V) (p : Z ⟶ T) (i : V ⟶ Z),
    j v = x ∧ Etale j ∧ IsAffine V ∧ IsAffine Z ∧ Flat p ∧ IsPullback i (j ≫ q) p u

theorem covers {u : S ⟶ T} {q : X ⟶ S} {x : X} (a : Y ⟶ X) [Etale a] (y : Y)
    (hy : a y = x) (h : At u (a ≫ q) y) : At u q x := by
  obtain ⟨V, Z, j, v, p, i, hv, he, hV, hZ, hp, hi⟩ := h
  exact ⟨V, Z, j ≫ a, v, p, i, by rw [Scheme.Hom.comp_apply, hv, hy], inferInstance,
    hV, hZ, hp, by rw [Category.assoc]; exact hi⟩

theorem over_spec {u : S ⟶ T} {q : Spec (CommRingCat.of R) ⟶ S}
    {p : Spec (CommRingCat.of A) ⟶ T} [Flat p]
    {l : A →+* R} (hl : Function.Surjective l)
    (h : IsPullback (sp l) q p u) (a : X ⟶ Spec (CommRingCat.of R)) [Etale a]
    (x : X) : At u (a ≫ q) x := by
  let : Algebra A R := l.toAlgebra
  obtain ⟨V, j, Q, i, hj, ⟨v, hv⟩, hp, hi⟩ :=
    etaleSchemeChartLiftAtPoint (R := A) a hl x
  let : IsClosedImmersion (sp l) := IsClosedImmersion.spec_of_surjective _ hl
  let : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hi.flip inferInstance
  let d := Spec.algebraMap A Q.Ring
  exact ⟨V, _, j, v, d ≫ p, i, hv, inferInstance, isAffine_of_isAffineHom i,
    inferInstance, inferInstance, by rw [← Category.assoc]; exact hi.paste_vert h⟩

end AffineLift

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
