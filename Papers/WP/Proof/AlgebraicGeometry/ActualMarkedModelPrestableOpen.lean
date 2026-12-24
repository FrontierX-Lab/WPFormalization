import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelFieldConnectedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarConstantGenusOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveConstants

/-! The original proper flat nodal marked coefficient model is genuinely
prestable of its geometric generic genus on an actual generic base open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

set_option maxHeartbeats 1100000 in
-- Geometric connectedness and arithmetic genus are compared on the same original field fibres.
/-- On an actual generic open, every field-valued fibre of an original
proper flat pointed nodal model is prestable of its original generic genus. -/
theorem exists_actualProperFlatMarkedGeneric_prestableOpen
    (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {X : Scheme.{0}} {g : ℕ}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (m : Spec (CommRingCat.of A) ⟶ X) (hm : m ≫ p = 𝟙 _)
    (F : PrestableFieldFibre (pullback.fst (scalar A L) p) g) :
    ∃ W : (Spec (CommRingCat.of A)).Opens, (⊥ : PrimeSpectrum A) ∈ W ∧
      ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of A)),
        y (IsLocalRing.closedPoint E) ∈ W →
          Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨U, hU, hConn⟩ := exists_actualProperFlatMarkedGeneric_connectedOpen A K L b p m hm F
  obtain ⟨V, hV, hGen⟩ := exists_actualProperCurveGenericGenus_constantOpen A K L b p F
  refine ⟨U ⊓ V, ⟨hU, hV⟩, ?_⟩
  intro E _ y hy
  let Z := pullback p y
  let q := pullback.snd p y
  let : IsProper q := inferInstanceAs (IsProper (pullback.snd p y))
  let : ConnectedSpace ↥Z := hConn E y hy.1
  let hN := hp E y
  let : IsReduced Z := atWorstNodal_isReduced q hN
  let m' : Spec (CommRingCat.of E) ⟶ Z :=
    pullback.lift (y ≫ m) (𝟙 _) (by simp [Category.assoc, hm])
  have hm' : m' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  exact ⟨{
    proper := inferInstance
    dimension := actualProperNodalFieldFibre_dimension_eq_one p hp y
    constants := WP.AlgebraicGeometry.actualProperReducedConnected_constants q m' hm'
    finiteH1 := actualProperNodalCurve_nativeH1_finite q hN
    genus := (actualFamilyResidueGenus_fieldPoint p y).symm.trans (hGen _ hy.2)
    nodal := hN }⟩

/-- The original injective pointed stable coefficient model has a genuine
open of complete prestable fibres of the original genus. -/
theorem exists_actualStableScalarPointedModel_prestableOpen
    (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {R : Type} [CommRing R] [Algebra A R]
    {X : Scheme.{0}} {g n : ℕ} (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Spec (CommRingCat.of A) ⟶ X) (hm : m ≫ p = 𝟙 _) :
    ∃ W : (Spec (CommRingCat.of A)).Opens, (⊥ : PrimeSpectrum A) ∈ W ∧
      ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of A)),
        y (IsLocalRing.closedPoint E) ∈ W →
          Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨G⟩ := actualStableScalarModel_genericPrestable A K L b F hAR p hp E hE
  exact exists_actualProperFlatMarkedGeneric_prestableOpen A K L b p hp m hm G

end WP.AlgebraicGeometry.MarkedCurves
