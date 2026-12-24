import Papers.WP.Proof.AlgebraicGeometry.ActualNodeNeighbourhoodEtalePreimage
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineClosedFibreScheme
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalAffineNeighbourhood
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual common node neighbourhood of a closed fibre yields a chart of the original
scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 800000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- At the original point of a closed fibre, a genuine flat scheme over a Noetherian affine base
has the original relative node diagram whenever its actual fibre has a common node neighbourhood. -/
theorem relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase
    {R : Type} [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [LocallyOfFinitePresentation f]
    (m : Ideal R) [m.IsMaximal] :
    let K := R ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∀ (x : ↥(pullback i f)), NodeNeighbourhood (pullback.fst i f) x →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ X)
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
          AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
          left y = pullback.snd i f x ∧ left ≫ f =
            right ≫ relativeAffineNodeProjection h ≫
              Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  intro K i x c
  let : Field K := Ideal.Quotient.field m
  obtain ⟨A, j, hj, a, ha⟩ := Scheme.exists_Spec_apply_eq (pullback.snd i f x)
  let : IsOpenImmersion j := hj
  let : Algebra R A := (Spec.preimage (j ≫ f)).hom.toAlgebra
  let g : Spec A ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hg : g = j ≫ f := Spec.map_preimage _
  have hFlat : Flat g := hg.symm ▸ inferInstanceAs (Flat (j ≫ f))
  have hFin : LocallyOfFinitePresentation g :=
    hg.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (j ≫ f))
  let : Module.Flat R A := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hFlat)
  let : FinitePresentation R A := RingHom.finitePresentation_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hFin)
  let h := IsPullback.of_hasPullback i f
  let h' := IsPullback.of_hasPullback i g
  have h'Comp : IsPullback (pullback.fst i g) (pullback.snd i g) i (j ≫ f) := hg ▸ h'
  let comparison := h.lift (pullback.fst i g) (pullback.snd i g ≫ j)
    (by rw [h'.w, Category.assoc, hg])
  have hFst : comparison ≫ pullback.fst i f = pullback.fst i g := h.lift_fst _ _ _
  have hSnd : comparison ≫ pullback.snd i f = pullback.snd i g ≫ j := h.lift_snd _ _ _
  let : AlgebraicGeometry.Etale comparison := MorphismProperty.of_isPullback
    (P := @AlgebraicGeometry.Etale) (h'Comp.of_right' h).flip (inferInstance :
      AlgebraicGeometry.Etale j)
  have hBasePoint : i (pullback.fst i f x) = g a := by
    change (pullback.fst i f ≫ i) x = g a
    rw [pullback.condition, Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, ha]
  obtain ⟨t, _, ht⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := i) (g := g) (pullback.fst i f x) a hBasePoint
  let : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let : IsClosedImmersion (pullback.snd i f) := inferInstance
  have htOriginal : comparison t = x := by
    apply (IsClosedImmersion.isClosedEmbedding (pullback.snd i f)).injective
    change (comparison ≫ pullback.snd i f) t = pullback.snd i f x
    rw [hSnd, Scheme.Hom.comp_apply, ht, ha]
  let e := relativeNodeAffineClosedFibreIso (A := A) m
  let k := e.hom ≫ comparison
  let z := e.inv t
  have hk : k z = x := by
    change (e.inv ≫ e.hom ≫ comparison) t = x
    rw [Iso.inv_hom_id_assoc]
    exact htOriginal
  have hkGround : k ≫ pullback.fst i f =
      Spec.map (CommRingCat.ofHom (algebraMap K (A ⧸ m.map (algebraMap R A)))) := by
    change (e.hom ≫ comparison) ≫ pullback.fst i f = _
    rw [Category.assoc, hFst]
    exact relativeNodeAffineClosedFibreIso_ground m
  let : AlgebraicGeometry.Etale k := inferInstanceAs (AlgebraicGeometry.Etale (e.hom ≫ comparison))
  obtain ⟨d⟩ := nodeNeighbourhood_etalePreimage k (pullback.fst i f) _ hkGround z (hk.symm ▸ c)
  obtain ⟨C, cRing, cAlg, hParam, Y, y, left₀, right, hc, hl, hr, hy, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_affineNodeNeighbourhood_arbitraryBase m z d
  let : AlgebraicGeometry.Etale left₀ := hl
  refine ⟨C, cRing, cAlg, hParam, Y, y, left₀ ≫ j, right, hc,
    inferInstanceAs (AlgebraicGeometry.Etale (left₀ ≫ j)), hr, ?_, ?_⟩
  · change j (left₀ y) = _
    rw [hy]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (m.map (algebraMap R A)))) ≫ j) z = _
    rw [← relativeNodeAffineClosedFibreIso_source (A := A) m, Category.assoc,
      ← hSnd, ← Category.assoc]
    change pullback.snd i f (k z) = _
    rw [hk]
  · rw [Category.assoc, ← hg]
    exact hGround

set_option maxHeartbeats 800000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_schemeClosedFibre
    {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [LocallyOfFiniteType f]
    (m : Ideal R) [m.IsMaximal] :
    let K := R ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∀ (x : ↥(pullback i f)), NodeNeighbourhood (pullback.fst i f) x →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ X)
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
          AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
          left y = pullback.snd i f x ∧ left ≫ f =
            right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R
              C)) :=
  let : LocallyOfFinitePresentation f := ⟨by
    intro U hU V hV hVU
    let : IsNoetherianRing Γ(Spec (CommRingCat.of R), U) :=
      IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    exact RingHom.FinitePresentation.of_finiteType.mp (f.finiteType_appLE hU hV hVU)⟩
  relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase f m

end WP.AlgebraicGeometry
