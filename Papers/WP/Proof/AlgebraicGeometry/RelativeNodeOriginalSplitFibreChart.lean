import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalCriticalBase
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalSectionOriginalChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeHypersurfacePrincipalOpen
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleHypersurfaceBaseChange
import Mathlib.RingTheory.Localization.Submodule

/-! The actual relative pointed étale node diagram of the original affine family with split fibre
equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential Module TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

private theorem specMap_ground {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact f.commutes r

private theorem specMap_scalarTower {R C B : Type} [CommRing R] [CommRing C] [CommRing B]
    [Algebra R C] [Algebra R B] [Algebra C B] [IsScalarTower R C B] :
    Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  rw [IsScalarTower.algebraMap_eq R C B]
  change Spec.map (CommRingCat.ofHom (algebraMap R C) ≫ CommRingCat.ofHom (algebraMap C B)) = _
  exact Spec.map_comp _ _

/-- The actual affine hypersurface with split fibre equation has its original relative étale
standard-node diagram over an étale base neighborhood. -/
theorem relativeNodeOriginalEtaleChart_of_splitFibreEquation_arbitraryBase
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (m : Ideal R) (q : Ideal A) [q.IsPrime] (hm : m.map (algebraMap R A) ≤ q)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hW0 : w 0 ∈ q) (hW1 : w 1 ∈ q) (g : A) (hg : g ∈ q)
    (hFibre : g - w 0 * w 1 ∈ m.map (algebraMap R A)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {g})))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
        (left y).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {g})) = q ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ Ideal.span {g}))) =
          right ≫ relativeAffineNodeProjection h ≫
            Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  obtain ⟨d, _, hEt, s, hpt, hgS, hwS, hbS, hCritS, hJetS⟩ :=
    relativeNodeOriginalCriticalBase m q hm b w hw hW0 hW1 g hg hFibre
  let T := Localization.Away d
  let f := fun i => algebraMap A T (relativeNodeCoordinateDerivation b i g)
  let I : Ideal T := Ideal.span (Set.range f)
  let C := T ⧸ I
  let a : T →ₐ[R] C := Ideal.Quotient.mkₐ R I
  let S := C ⊗[R] T
  let : CommRing S := inferInstanceAs (CommRing (C ⊗[R] T))
  let p := relativeNodeAmbientDiagonal a
  let wT := fun i => algebraMap A T (w i)
  let wS := fun i => relativeNodeAmbientTranslatedCoordinate a (wT i)
  let B := relativeNodeAmbientDiagonalBasis (C := C) (relativeNodeBaseChangedCoordinateBasis
    (T := T) b)
  let gT := algebraMap A T g
  let gS : S := 1 ⊗ₜ[R] gT
  let : Algebra.Etale R C := hEt
  let : Algebra.Smooth R T := Algebra.Smooth.comp R A T
  let : Algebra.Smooth C S := inferInstanceAs (Algebra.Smooth C (C ⊗[R] T))
  obtain ⟨e, _, Y, y, left₀, right, hL, hR, hY, hGround⟩ :=
    relativeNodeOriginalChart_of_criticalSection_arbitraryBase p s.asIdeal wS B hwS hbS gS hgS
      hCritS
      (Submodule.mem_sup_left hJetS)
  let U := Localization.Away e
  let h := -p gS
  let j₁ := relativeNodeLocalizedHypersurfaceHom (R := C) gS e
  let j₂ := relativeNodeEtaleHypersurfaceBaseHom (R := R) (C := C) gT
  let j₃ := relativeNodeLocalizedHypersurfaceHom (R := R) g d
  let left₁ := Spec.map (CommRingCat.ofHom j₁.toRingHom)
  let left₂ := Spec.map (CommRingCat.ofHom j₂.toRingHom)
  let left₃ := Spec.map (CommRingCat.ofHom j₃.toRingHom)
  let left := left₀ ≫ left₁ ≫ left₂ ≫ left₃
  have hC : Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hEt)
  let : Etale left₀ := hL
  let : IsOpenImmersion left₁ := relativeNodeLocalizedHypersurfaceHom_isOpenImmersion gS e
  let : Etale left₂ := HasRingHomProperty.Spec_iff.mpr
    (relativeNodeEtaleHypersurfaceBaseHom_etale gT)
  let : IsOpenImmersion left₃ := relativeNodeLocalizedHypersurfaceHom_isOpenImmersion g d
  refine ⟨C, inferInstance, inferInstance, h, Y, y, left, right, hC,
    inferInstanceAs (Etale (left₀ ≫ left₁ ≫ left₂ ≫ left₃)), hR, ?_, ?_⟩
  · ext x
    change j₁ (j₂ (j₃ (Ideal.Quotient.mk (Ideal.span {g}) x))) ∈ (left₀ y).asIdeal ↔ x ∈ q
    simp only [j₁, j₂, j₃, relativeNodeLocalizedHypersurfaceHom_mk]
    change (1 : C) ⊗ₜ[R] algebraMap A T x ∈
      (left₀ y).asIdeal.comap ((Ideal.Quotient.mk _).comp (algebraMap S U)) ↔ x ∈ q
    rw [hY]
    change relativeNodeAmbientDiagonal a ((1 : C) ⊗ₜ[R] algebraMap A T x) ∈ s.asIdeal ↔ _
    rw [relativeNodeAmbientDiagonal_tmul, one_mul]
    exact SetLike.ext_iff.mp hpt x
  · unfold left
    simp only [Category.assoc]
    rw [show left₃ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ Ideal.span {g}))) = _
        from specMap_ground j₃]
    rw [show left₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (T ⧸ Ideal.span {gT}))) = _
        from specMap_ground j₂]
    rw [specMap_scalarTower (R := R) (C := C) (B := S ⧸ Ideal.span ({gS} : Set S))]
    rw [← Category.assoc left₁,
      show left₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap C (S ⧸ Ideal.span ({gS} : Set S)))) = _
        from specMap_ground j₁]
    rw [← Category.assoc left₀, hGround, Category.assoc]

/-- The original split-fibre chart over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_splitFibreEquation
    {R A : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (m : Ideal R) (q : Ideal A) [q.IsPrime] (hm : m.map (algebraMap R A) ≤ q)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hW0 : w 0 ∈ q) (hW1 : w 1 ∈ q) (g : A) (hg : g ∈ q)
    (hFibre : g - w 0 * w 1 ∈ m.map (algebraMap R A)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {g})))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
        (left y).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {g})) = q ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ Ideal.span {g}))) =
          right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R C))
  := relativeNodeOriginalEtaleChart_of_splitFibreEquation_arbitraryBase m q hm b w hw hW0 hW1
    g hg hFibre

end WP.AlgebraicGeometry
