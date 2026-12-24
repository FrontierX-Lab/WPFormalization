import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAnalyticCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeChartCover

/-! For a dual-number test of xy = a, one obstruction identifies the smoothing parameter. -/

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


variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a

abbrev first : N := Ideal.Quotient.mk (equationIdeal R a) (innerX R)
abbrev second : N := Ideal.Quotient.mk (equationIdeal R a) (outerY R)

def Extends (β : N →+* ℂ) (r : R →+* dual) : Prop :=
  ∃ f : N →+* dual, quotient.comp f = β ∧ f.comp (algebraMap R (N)) = r

theorem from_values (β : N →+* ℂ) (r : R →+* dual)
    (h : quotient.comp r = β.comp (algebraMap R (N)))
    (x y : dual) (hx : x.fst = β (first a)) (hy : y.fst = β (second a))
    (he : x * y = r a) : Extends a β r := by
  let _ := r.toAlgebra
  let f : N →ₐ[R] dual :=
    Ideal.Quotient.liftₐ (equationIdeal R a) (Polynomial.aevalAeval x y) (by
      change equationIdeal R a ≤ RingHom.ker (Polynomial.aevalAeval x y).toRingHom
      rw [equationIdeal, Ideal.span_le]
      rintro _ ⟨rfl⟩
      change Polynomial.aevalAeval x y (equation R a) = 0
      rw [equation, map_sub, map_mul]
      simp [innerX, outerY, show x * y = algebraMap R dual a from he])
  have h₁ : f (first a) = x := Polynomial.aevalAeval_X x y
  have h₂ : f (second a) = y := Polynomial.aevalAeval_Y x y
  have hr : f.toRingHom.comp (algebraMap R (N)) = r := RingHom.ext f.commutes
  refine ⟨f.toRingHom,?_,hr⟩
  let _ := (quotient.comp r).toAlgebra
  let F : N →ₐ[R] ℂ :=
    { __ := quotient.comp f.toRingHom
      commutes' := fun z => congrArg quotient (f.commutes z) }
  let B : N →ₐ[R] ℂ := { __ := β, commutes' := fun z => DFunLike.congr_fun h.symm z }
  suffices F = B from congrArg AlgHom.toRingHom this
  apply Ideal.Quotient.algHom_ext
  apply (Polynomial.aevalAevalEquiv R ℂ).symm.injective
  exact Prod.ext ((congrArg quotient h₁).trans hx) ((congrArg quotient h₂).trans hy)

theorem factor_eq (β : N →+* ℂ) (r : R →+* dual)
    (h : quotient.comp r = β.comp (algebraMap R (N))) :
    (r a).fst = β (first a) * β (second a) := by
  rw [← map_mul,show first a * second a = _ from coordinate_relation R a]
  exact DFunLike.congr_fun h a

theorem obstruction (β : N →+* ℂ) (r : R →+* dual)
    (h : quotient.comp r = β.comp (algebraMap R (N))) (hn : ¬ Extends a β r) :
    β (first a) = 0 ∧ β (second a) = 0 := by
  have hf := factor_eq a β r h
  constructor
  · by_contra hx
    apply hn
    apply from_values a β r h (β (first a),0) (β (second a),(r a).snd / β (first a)) rfl rfl
    apply TrivSqZeroExt.ext
    · exact hf.symm
    simp [TrivSqZeroExt.snd_mul,mul_div_cancel₀ _ hx]
  by_contra hy
  apply hn
  apply from_values a β r h (β (first a),(r a).snd / β (second a)) (β (second a),0) rfl rfl
  apply TrivSqZeroExt.ext
  · exact hf.symm
  simp [TrivSqZeroExt.snd_mul,div_mul_cancel₀ _ hy]

theorem test (β : N →+* ℂ) (r : R →+* dual)
    (h : quotient.comp r = β.comp (algebraMap R (N)))
    (hx : β (first a) = 0) (hy : β (second a) = 0) :
    Extends a β r ↔ (r a).snd = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    have he : (f (first a)).fst = 0 := (DFunLike.congr_fun hf _).trans hx
    have he' : (f (second a)).fst = 0 := (DFunLike.congr_fun hf _).trans hy
    rw [RingHom.comp_apply,← coordinate_relation R a,map_mul]
    change (f (first a) * f (second a)).snd = 0
    simp [TrivSqZeroExt.snd_mul,he,he']
  intro hh
  apply from_values a β r h 0 0 hx.symm hy.symm
  rw [mul_zero]
  apply TrivSqZeroExt.ext
  · rw [factor_eq a β r h,hx,zero_mul]
    rfl
  exact hh.symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
