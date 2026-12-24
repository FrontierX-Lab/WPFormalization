import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeJet

/-! Persistence of the node origin in the image of a chosen étale neighbourhood. -/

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


open scoped Polynomial.Bivariate
local notation "o" => IsLocalRing.closedPoint ℂ

theorem mem_basic {R : Type} [CommRing R] (z : k ⟶ Spec (CommRingCat.of R)) (r : R) :
    z o ∈ PrimeSpectrum.basicOpen r ↔ pull z r ≠ 0 := by
  let f := pull z
  have he : z = sp f := (Spec.map_preimage _).symm
  change _ ↔ f r ≠ 0
  rw [he]
  change f r ∉ (IsLocalRing.maximalIdeal ℂ) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a

def at_zero (r : R →+* ℂ) (h : r a = 0) : N →+* ℂ :=
  Ideal.Quotient.lift (equationIdeal R a)
    (r.comp (constantCoeff.comp constantCoeff)) (by
      change equationIdeal R a ≤ RingHom.ker (r.comp (constantCoeff.comp constantCoeff))
      rw [equationIdeal,Ideal.span_le,Set.singleton_subset_iff]
      change r (constantCoeff (constantCoeff (equation R a))) = 0
      simp [equation,innerX,outerY,h])

theorem origin_eq (β : N →+* ℂ) (hx : β (first a) = 0) (hy : β (second a) = 0)
    (r : R[X][Y]) :
    β (Ideal.Quotient.mk _ r) =
      β (algebraMap R (N) (constantCoeff (constantCoeff r))) := by
  let f := β.comp (Ideal.Quotient.mk (equationIdeal R a))
  let g := (β.comp (algebraMap R (N))).comp (constantCoeff.comp constantCoeff)
  have hh : f = g := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro t
        change f (Polynomial.C (Polynomial.C t)) = g (Polynomial.C (Polynomial.C t))
        simp only [g,RingHom.comp_apply,constantCoeff_apply,coeff_C_zero]
        rfl
      · change β (first a) = g (Polynomial.C Polynomial.X)
        simp [hx,g]
    change β (second a) = g Polynomial.X
    simp [hy,g]
  exact DFunLike.congr_fun hh r

theorem persists {Z : Scheme.{0}} (n : Z ⟶ Spec (CommRingCat.of (N))) [Etale n]
    (m : k ⟶ Z) (hx : pull (m ≫ n) (first a) = 0) (hy : pull (m ≫ n) (second a) = 0) :
    ∃ r : R, pull (m ≫ n ≫ relativeAffineNodeProjection a) r ≠ 0 ∧
      ∀ u : k ⟶ Spec (CommRingCat.of R), pull u r ≠ 0 → pull u a = 0 →
        ∃ w : k ⟶ Z, w ≫ n ≫ relativeAffineNodeProjection a = u ∧
          pull (w ≫ n) (first a) = 0 ∧ pull (w ≫ n) (second a) = 0 := by
  have ht : (m ≫ n) o ∈ Set.range n := ⟨m o,rfl⟩
  obtain ⟨_,⟨r,rfl⟩,hr,hr'⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    n.isOpenMap.isOpen_range _ ht
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨constantCoeff (constantCoeff t),?_,?_⟩
  · have he := (mem_basic _ _).mp hr
    rw [origin_eq a _ hx hy] at he
    rw [← Category.assoc,pull,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map]
    exact he
  intro u hu ha
  let f := at_zero a (pull u) ha
  have hf : sp f o ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (equationIdeal R a) t) := by
    rw [mem_basic,pull,sp,Spec.preimage_map]
    exact hu
  obtain ⟨z,hz⟩ := hr' hf
  obtain ⟨w,hw,_⟩ := actualEtale_lift_algebraicallyClosedPoint n (sp f) z hz
  refine ⟨w,?_,?_,?_⟩
  · rw [← Category.assoc,hw]
    apply Spec.preimage_injective
    rw [Spec.preimage_comp,sp,relativeAffineNodeProjection,Spec.preimage_map,Spec.preimage_map]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change pull u (constantCoeff (constantCoeff (Polynomial.C (Polynomial.C z)))) = _
    simp only [constantCoeff_apply,coeff_C_zero]
  · rw [hw,pull,sp,Spec.preimage_map]
    change pull u (constantCoeff (constantCoeff (innerX R))) = 0
    simp [innerX]
  rw [hw,pull,sp,Spec.preimage_map]
  change pull u (constantCoeff (constantCoeff (outerY R))) = 0
  simp [outerY]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
