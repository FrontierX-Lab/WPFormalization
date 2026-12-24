import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedSection

/-! Descent on original affine charts for a change of the marked family itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g)
    (F G : StableMarkedCurveFamily S g 1)
    (a : MarkedFamilyIso F.prestable.projection G.prestable.projection
      F.prestable.marks G.prestable.marks)

private abbrev A (i : S.affineOpens) := Γ(S, i.val)
private abbrev J := actualForgetOnlyMarkCanonicalAffineDiagram s F h
private abbrev c := actualForgetOnlyMarkCanonicalAffineComparison s F h
private abbrev W (i : S.affineOpens) :=
  letI : IsNoetherianRing (A i) := IsLocallyNoetherian.component_noetherian i
  actualStableCanonicalFiniteFrames_arbitraryBase (stableFamilyAffineOpen F i)
private abbrev e (i : S.affineOpens) :=
  a.cartesian (stableAffineOpenBase i) F.prestable.section_eq G.prestable.section_eq

set_option maxRecDepth 4200 in
set_option maxHeartbeats 7500000 in
-- Compare both frame choices through the original Cartesian square for the marked arrow.
private theorem exists_arrow {i j : S.affineOpens} (f : i ⟶ j) :
    ∃ t : (J s h F).obj i ⟶ (J s h G).obj j,
      c s h F i ≫ t = (e F G a i).iso.hom ≫ stableFamilyAffineOpenMap G f ≫ c s h G j := by
  let _ : IsNoetherianRing (A i) := IsLocallyNoetherian.component_noetherian i
  let _ : IsNoetherianRing (A j) := IsLocallyNoetherian.component_noetherian j
  let r : A j ⟶ A i := S.presheaf.map (homOfLE (show i.val ≤ j.val from leOfHom f)).op
  let _ : Algebra (A j) (A i) := r.hom.toAlgebra
  let _ : Module.Flat (A j) (A i) :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp
      (inferInstanceAs (Flat (stableAffineOpenBaseMap f))))
  let _ : Algebra ℂ (A j) := (openGroundConstants s j.val).hom.toAlgebra
  let _ : Algebra ℂ (A i) := (openGroundConstants s i.val).hom.toAlgebra
  let m := (e F G a i).trans (stableFamilyAffineOpenMarkedRestriction G f)
  obtain ⟨t, _, he⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChangeOfMarkedIso
    (stableFamilyAffineOpen G j) (W G j) (stableFamilyAffineOpen F i) (W F i) m h
  refine ⟨t, he.trans ?_⟩
  let P := stableFamilyAffineOpenMap_cartesian G f
  change (((e F G a i).iso.hom ≫ P.isoPullback.hom) ≫ pullback.fst _ _) ≫ c s h G j = _
  rw [Category.assoc (e F G a i).iso.hom P.isoPullback.hom (pullback.fst _ _),
    P.isoPullback_hom_fst, Category.assoc]

set_option maxHeartbeats 2200000 in
-- Uniqueness uses epimorphy of the very same comparison on the chart.
/-- Each original marked isomorphism induces a unique arrow of the contracted
affine models, identified by its action on the original curves. -/
theorem actualForgetOnlyMarkCanonicalAffine_uniqueArrow (i : S.affineOpens) :
    ∃! t : (J s h F).obj i ⟶ (J s h G).obj i,
      c s h F i ≫ t = (e F G a i).iso.hom ≫ c s h G i := by
  obtain ⟨t, ht⟩ := exists_arrow s h F G a (𝟙 i)
  let Y := (stableFamilyAffineOpen G i).prestable.curve
  have hv : stableFamilyAffineOpenMap G (𝟙 i) ≫ c s h G i = c s h G i :=
    (congrArg (fun z : Y ⟶ Y => z ≫ c s h G i) (stableFamilyAffineOpenMap_id G i)).trans
      (Category.id_comp (c s h G i))
  have he : c s h F i ≫ t = (e F G a i).iso.hom ≫ c s h G i :=
    ht.trans (congrArg (fun z : Y ⟶ (J s h G).obj i => (e F G a i).iso.hom ≫ z) hv)
  let _ : Epi (c s h F i) := actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
  exact ⟨t, he, fun b hb => (cancel_epi (c s h F i)).mp (hb.trans he.symm)⟩

end WP.AlgebraicGeometry.MarkedCurves
