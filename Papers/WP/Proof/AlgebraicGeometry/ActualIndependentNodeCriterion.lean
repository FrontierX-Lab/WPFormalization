import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeEquation

/-! Section tests descend and ascend along both étale sides of a relative node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)


open Forget.Fibre

abbrev pull {R B : Type} [CommRing R] [CommRing B]
    (u : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R)) := (Spec.preimage u).hom

theorem equation_iff {R : Type} [CommRing R] (a : R)
    (m : k ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R a)))
    (t : D ⟶ Spec (CommRingCat.of R)) :
    (∃ v : D ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R a)),
      red ≫ v = m ∧ v ≫ relativeAffineNodeProjection a = t) ↔
      Extends a (pull m) (pull t) := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    refine ⟨pull v,?_,?_⟩
    · rw [pull,pull,Spec.preimage_comp,red,sp,Spec.preimage_map]
      rfl
    rw [pull,pull,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map]
    rfl
  rintro ⟨f,hf,ht⟩
  refine ⟨sp f,?_,?_⟩
  · apply Spec.preimage_injective
    rw [Spec.preimage_comp,red,sp,sp,Spec.preimage_map,Spec.preimage_map]
    exact CommRingCat.hom_ext hf
  apply Spec.preimage_injective
  rw [Spec.preimage_comp,relativeAffineNodeProjection,sp,Spec.preimage_map,Spec.preimage_map]
  exact CommRingCat.hom_ext ht

variable {X S Z : Scheme.{0}} {p : X ⟶ S} {j : Z ⟶ X} [Etale j]
    (C : ActualRelativeStandardNodeChart p j) (m : k ⟶ Z)

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

abbrev special := m ≫ C.n ≫ relativeAffineNodeProjection C.smoothing

theorem lift_iff (t : D ⟶ Spec (CommRingCat.of C.coeff)) (ht : red ≫ t = special C m) :
    (∃ v : D ⟶ X, red ≫ v = m ≫ j ∧ v ≫ p = t ≫ C.v) ↔
      Extends C.smoothing (pull (m ≫ C.n)) (pull t) := by
  rw [← equation_iff]
  constructor
  · rintro ⟨v,hv,hv'⟩
    obtain ⟨w,hw,hw'⟩ := Jet.lift j v m hv
    refine ⟨w ≫ C.n,by rw [← Category.assoc,hw],Jet.ext C.v ?_ ?_⟩
    · rw [Category.assoc,← Category.assoc red,hw,ht]
    rw [Category.assoc,Category.assoc,← C.projection_eq,← Category.assoc,hw',hv']
  rintro ⟨v,hv,hv'⟩
  obtain ⟨w,hw,hw'⟩ := Jet.lift C.n v m hv
  exact ⟨w ≫ j,by rw [← Category.assoc,hw],
    by rw [Category.assoc,C.projection_eq,← Category.assoc,hw',← Category.assoc,hv']⟩

omit [Etale j] in
theorem reduced (t : D ⟶ Spec (CommRingCat.of C.coeff)) (ht : red ≫ t = special C m) :
    quotient.comp (pull t) = (pull (m ≫ C.n)).comp
      (algebraMap C.coeff (NodeTensor.CoordinateRing C.coeff C.smoothing)) := by
  rw [special,← Category.assoc] at ht
  have he := congrArg Spec.preimage ht
  rw [Spec.preimage_comp,Spec.preimage_comp,red,sp,relativeAffineNodeProjection,
    Spec.preimage_map,Spec.preimage_map] at he
  exact congrArg CommRingCat.Hom.hom he

theorem criterion
    (t₀ : D ⟶ Spec (CommRingCat.of C.coeff)) (h₀ : red ≫ t₀ = special C m)
    (hn : ¬ ∃ v : D ⟶ X, red ≫ v = m ≫ j ∧ v ≫ p = t₀ ≫ C.v)
    (t : D ⟶ Spec (CommRingCat.of C.coeff)) (ht : red ≫ t = special C m) :
    (∃ v : D ⟶ X, red ≫ v = m ≫ j ∧ v ≫ p = t ≫ C.v) ↔
      (pull t C.smoothing).snd = 0 := by
  rw [lift_iff C m _ h₀] at hn
  obtain ⟨hx,hy⟩ := obstruction _ _ _ (reduced C m t₀ h₀) hn
  exact (lift_iff C m _ ht).trans (test _ _ _ (reduced C m t ht) hx hy)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
