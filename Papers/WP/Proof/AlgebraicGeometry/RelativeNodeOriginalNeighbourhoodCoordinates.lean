import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalLiftedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeAffineCoordinates
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! The actual common scheme node neighbourhood supplies the original affine coordinate chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Algebra AlgebraicGeometry CategoryTheory
open WP.Geometry.NodeAlgebra WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

local instance (K : Type) [Field K] : CommRing (CoordinateRing K) := Ideal.Quotient.commRing (nodeIdeal K)

/-- The literal binary nodal fibre is the original plane node, through its original two functions. -/
def relativeNodeOriginalFibreEquiv (K : Type) [Field K] :
    RelativeNodeBinaryFibreRing K ≃ₐ[K] CoordinateRing K := by
  apply Ideal.quotientEquivAlg _ _ (relativeNodeOriginalPlaneEquiv K)
  unfold nodeIdeal
  rw [Ideal.map_span, Set.image_singleton, map_mul]
  change Ideal.span {innerX K * outerY K} =
    Ideal.span {relativeNodeOriginalPlaneEquiv K (MvPolynomial.X 0) *
      relativeNodeOriginalPlaneEquiv K (MvPolynomial.X 1)}
  rw [relativeNodeOriginalPlaneEquiv_X_zero, relativeNodeOriginalPlaneEquiv_X_one]

theorem relativeNodeOriginalFibreEquiv_X_zero (K : Type) [Field K] :
    relativeNodeOriginalFibreEquiv K (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = xClass K := by
  change Ideal.Quotient.mk (nodeIdeal K) (relativeNodeOriginalPlaneEquiv K (MvPolynomial.X 0)) = _
  rw [relativeNodeOriginalPlaneEquiv_X_zero]
  rfl

theorem relativeNodeOriginalFibreEquiv_X_one (K : Type) [Field K] :
    relativeNodeOriginalFibreEquiv K (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = yClass K := by
  change Ideal.Quotient.mk (nodeIdeal K) (relativeNodeOriginalPlaneEquiv K (MvPolynomial.X 1)) = _
  rw [relativeNodeOriginalPlaneEquiv_X_one]
  rfl

private theorem nodeEtaleFormallyEtale {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.Etale) : f.FormallyEtale := by
  let : Algebra A B := f.toAlgebra
  let : Algebra.Etale A B := hf
  change FormallyEtale A B
  infer_instance

/-- An affine window in the genuine common node neighbourhood gives both exact fibre coordinate
maps, with the point over the original fibre point and both coordinates vanishing there. -/
theorem nodeNeighbourhood_affineOriginalCoordinates
    {K V : Type} [Field K] [CommRing V] [Algebra K V]
    (x : PrimeSpectrum V)
    (c : NodeNeighbourhood (Spec.map (CommRingCat.ofHom (algebraMap K V))) x) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra K Z) (_ : Algebra V Z)
      (_ : IsScalarTower K V Z) (_ : Algebra.Etale V Z)
      (z : PrimeSpectrum Z) (f : RelativeNodeBinaryFibreRing K →ₐ[K] Z),
      PrimeSpectrum.comap (algebraMap V Z) z = x ∧ f.toRingHom.FormallyEtale ∧
      ∀ i : Fin 2, f (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ z.asIdeal := by
  obtain ⟨U, j, hj, z, hz⟩ := Scheme.exists_Spec_apply_eq c.point
  let Z : Type := U
  let a := (Spec.preimage (j ≫ c.toCurve)).hom
  let t := (Spec.preimage (j ≫ c.toNode)).hom
  let : IsOpenImmersion j := hj
  let : AlgebraicGeometry.Etale c.toCurve := c.curveEtale
  let : AlgebraicGeometry.Etale c.toNode := c.nodeEtale
  let : Algebra V Z := a.toAlgebra
  let : Algebra K Z := (a.comp (algebraMap K V)).toAlgebra
  let : IsScalarTower K V Z := IsScalarTower.of_algebraMap_eq (R := K) (S := V) (A := Z) fun _ => rfl
  have ha₀ : AlgebraicGeometry.Etale (Spec.map (Spec.preimage (j ≫ c.toCurve))) := by
    rw [Spec.map_preimage]
    infer_instance
  have ht₀ : AlgebraicGeometry.Etale (Spec.map (Spec.preimage (j ≫ c.toNode))) := by
    rw [Spec.map_preimage]
    infer_instance
  have ha : a.Etale := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mp ha₀
  have ht : t.Etale := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mp ht₀
  let : Algebra.Etale V Z := ha
  have hGround : t.comp (algebraMap K (CoordinateRing K)) = a.comp (algebraMap K V) := by
    have h : Spec.map (CommRingCat.ofHom (t.comp (algebraMap K (CoordinateRing K)))) =
        Spec.map (CommRingCat.ofHom (a.comp (algebraMap K V))) := by
      rw [show CommRingCat.ofHom (t.comp (algebraMap K (CoordinateRing K))) =
          CommRingCat.ofHom (algebraMap K (CoordinateRing K)) ≫ Spec.preimage (j ≫ c.toNode) from rfl,
        show CommRingCat.ofHom (a.comp (algebraMap K V)) =
          CommRingCat.ofHom (algebraMap K V) ≫ Spec.preimage (j ≫ c.toCurve) from rfl,
        Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc]
      exact congrArg (j ≫ ·) c.ground_square.symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let tK : CoordinateRing K →ₐ[K] Z := { __ := t, commutes' := RingHom.congr_fun hGround }
  let f := tK.comp (relativeNodeOriginalFibreEquiv K).toAlgHom
  have hf : f.toRingHom.FormallyEtale :=
    nodeEtaleFormallyEtale (RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (relativeNodeOriginalFibreEquiv K).bijective) ht)
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, z, f, ?_, hf, ?_⟩
  · change Spec.map (Spec.preimage (j ≫ c.toCurve)) z = x
    rw [Spec.map_preimage, Scheme.Hom.comp_apply, hz, c.curve_point]
  · have ho : PrimeSpectrum.comap t z = nodeOrigin K := by
      change Spec.map (Spec.preimage (j ≫ c.toNode)) z = nodeOrigin K
      rw [Spec.map_preimage, Scheme.Hom.comp_apply, hz, c.origin_point]
    have ho' : z.asIdeal.comap t = (nodeOrigin K).asIdeal := congrArg PrimeSpectrum.asIdeal ho
    intro i
    change (relativeNodeOriginalFibreEquiv K) (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ z.asIdeal.comap t
    rw [ho', affineNodeOrigin_ideal_eq_span]
    fin_cases i
    · change (relativeNodeOriginalFibreEquiv K) (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∈ _
      rw [relativeNodeOriginalFibreEquiv_X_zero]
      exact Ideal.subset_span (by simp)
    · change (relativeNodeOriginalFibreEquiv K) (Ideal.Quotient.mk _ (MvPolynomial.X 1)) ∈ _
      rw [relativeNodeOriginalFibreEquiv_X_one]
      exact Ideal.subset_span (by simp)

end WP.AlgebraicGeometry
