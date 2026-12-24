import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineClosedFibreLift
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalAffineFibreChart

/-! The original affine curve's pointed étale split fibre chart extends to an actual relative
node diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 800000 in
-- The actual relative chart uses dependent affine and scalar data.
private theorem formallyEtale_ringEquiv {S T : Type} [CommRing S] [CommRing T]
    (e : S ≃+* T) : e.toRingHom.FormallyEtale := by
  let : Algebra S T := e.toRingHom.toAlgebra
  have h : RingHom.ker (algebraMap S T) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  apply (FormallyEtale.iff_of_surjective e.surjective).mpr
  rw [h]
  exact Ideal.mul_bot _

set_option maxHeartbeats 800000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original étale fibre chart at a split node yields an actual pointed relative
étale diagram, with the original affine curve and its base as the source and ground. -/
theorem relativeNodeOriginalEtaleChart_of_etaleFibreChart_arbitraryBase
    {R A U : Type} [CommRing R] [CommRing A] [CommRing U] [Algebra R A]
    [FinitePresentation R A] [Module.Flat R A] (m : Ideal R)
    [Algebra (R ⧸ m) U] [Algebra (A ⧸ m.map (algebraMap R A)) U]
    [IsScalarTower (R ⧸ m) (A ⧸ m.map (algebraMap R A)) U]
    [Etale (A ⧸ m.map (algebraMap R A)) U]
    (x : PrimeSpectrum U) (f : RelativeNodeBinaryFibreRing (R ⧸ m) →ₐ[R ⧸ m] U)
    (hf : f.toRingHom.FormallyEtale)
    (hx : ∀ i : Fin 2, f (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ x.asIdeal) :
    let j₀ := (algebraMap (A ⧸ m.map (algebraMap R A)) U).comp (Ideal.Quotient.mk _)
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of A))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
        AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
        left y = PrimeSpectrum.comap j₀ x ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) :=
            by
  intro j₀
  let V := A ⧸ m.map (algebraMap R A)
  let K := R ⧸ m
  let N := RelativeNodeBinaryFibreRing K
  obtain ⟨d, _, Q, e, he, y, hy⟩ := relativeNodeAffineClosedFibreChartLift (A := A) m x
  let B := Q.Ring
  let T := Localization.Away d
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq
    (R := R) (S := A) (A := B) fun _ => rfl
  let : Module.Flat R B := Module.Flat.trans R A B
  let : FinitePresentation R B := FinitePresentation.trans _ A _
  let J := m.map (algebraMap R B)
  let z₀ := PrimeSpectrum.comap e.toRingHom y
  let z := PrimeSpectrum.comap (Ideal.Quotient.mk J) z₀
  have hz : J ≤ z.asIdeal := by
    intro b hb
    change Ideal.Quotient.mk J b ∈ z₀.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact z₀.asIdeal.zero_mem
  let t : U →ₐ[K] T := IsScalarTower.toAlgHom K U T
  let b : N →ₐ[K] (B ⧸ J) := e.symm.toAlgHom.comp (t.comp f)
  have ht : t.toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (FormallyEtale.of_isLocalization (Submonoid.powers d))
  have hb : b.toRingHom.FormallyEtale := (hf.comp ht).comp (formallyEtale_ringEquiv
    e.symm.toRingEquiv)
  have hPoint (i : Fin 2) : b (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈
      z.asIdeal.map (Ideal.Quotient.mk J) := by
    change b (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈
      (z₀.asIdeal.comap (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk J)
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    change e (e.symm (t (f (Ideal.Quotient.mk _ (MvPolynomial.X i))))) ∈ y.asIdeal
    rw [e.apply_symm_apply]
    exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hy).symm _ |>.mp (hx i)
  obtain ⟨C, cRing, cAlg, h, Y, p, left₀, right, hc, hl, hr, hleft, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_affineFibre_arbitraryBase m z hz b hb hPoint
  let j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  let : AlgebraicGeometry.Etale j :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (inferInstance :
      Algebra.Etale A B))
  let : AlgebraicGeometry.Etale left₀ := hl
  refine ⟨C, cRing, cAlg, h, Y, p, left₀ ≫ j, right, hc,
    inferInstanceAs (AlgebraicGeometry.Etale (left₀ ≫ j)), hr, ?_, ?_⟩
  · change j (left₀ p) = _
    rw [hleft]
    apply PrimeSpectrum.ext
    ext a
    change e (Ideal.Quotient.mk J (algebraMap A B a)) ∈ y.asIdeal ↔ j₀ a ∈ x.asIdeal
    rw [he]
    exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hy) _
  · rw [Category.assoc]
    change left₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [← Spec.map_comp]
    change left₀ ≫ Spec.map (CommRingCat.ofHom ((algebraMap A B).comp (algebraMap R A))) = _
    rw [← IsScalarTower.algebraMap_eq R A B]
    exact hGround

set_option maxHeartbeats 800000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_etaleFibreChart
    {R A U : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing U] [Algebra R A]
    [FiniteType R A] [Module.Flat R A] (m : Ideal R)
    [Algebra (R ⧸ m) U] [Algebra (A ⧸ m.map (algebraMap R A)) U]
    [IsScalarTower (R ⧸ m) (A ⧸ m.map (algebraMap R A)) U]
    [Etale (A ⧸ m.map (algebraMap R A)) U]
    (x : PrimeSpectrum U) (f : RelativeNodeBinaryFibreRing (R ⧸ m) →ₐ[R ⧸ m] U)
    (hf : f.toRingHom.FormallyEtale)
    (hx : ∀ i : Fin 2, f (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ x.asIdeal) :
    let j₀ := (algebraMap (A ⧸ m.map (algebraMap R A)) U).comp (Ideal.Quotient.mk _)
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of A))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
        AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
        left y = PrimeSpectrum.comap j₀ x ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) :=
  let : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  relativeNodeOriginalEtaleChart_of_etaleFibreChart_arbitraryBase m x f hf hx

end WP.AlgebraicGeometry
