import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageFlatMarkedRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageEpi

/-! The scheme images of the original canonical contraction on affine base opens
form the actual restriction diagram, with transitions determined by the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1)

private abbrev J := S.affineOpens
private abbrev A (i : J (S := S)) := Γ(S, i.val)
private instance affine_ring_noetherian (i : J (S := S)) : IsNoetherianRing (A i) :=
  IsLocallyNoetherian.component_noetherian i

private abbrev localFamily (i : J (S := S)) := stableFamilyAffineOpen F i
private abbrev W (i : J (S := S)) :=
  actualStableCanonicalFiniteFrames_arbitraryBase (localFamily F i)
private abbrev O (i : J (S := S)) (n : Fin (W F i).size) := ((W F i).opens n).val
private abbrev u (i : J (S := S)) (n m : Fin (W F i).size) :
    Γ((localFamily F i).prestable.curve, O F i n ⊓ O F i m) :=
  actualOpenFrameTransition (O F i) (W F i).frame n m
private abbrev p (i : J (S := S)) := (localFamily F i).prestable.projection
private abbrev generated (i : J (S := S)) := actualAffineSectionProj_generatedMap (O F i)
    (u F i) (p F i)
    (fun n m => (actualOpenFrameTransition (O F i) (W F i).frame n m).isUnit)

@[instance_reducible] private def complexAlgebra (i : J (S := S)) : Algebra ℂ (A i) :=
  (openGroundConstants s i.val).hom.toAlgebra

/-- The coefficient projection of the original image on an affine open. -/
abbrev actualForgetOnlyMarkCanonicalAffineProjection (i : J (S := S)) :
    (generated F i).image ⟶ Spec Γ(S, i.val) :=
  (generated F i).imageι ≫ gradedProjToCoefficients (actualAffineSectionRing_grade (p F i)
    (O F i) (u F i))

/-- The original contraction on an affine chart, defined using its canonical line. -/
abbrev actualForgetOnlyMarkCanonicalAffineComparison (h : 2 < 2 * g) (i : J (S := S)) :
    (localFamily F i).prestable.curve ⟶ (generated F i).image :=
  letI : Algebra ℂ (A i) := complexAlgebra s i
  actualForgetOnlyMarkCanonical_globalImageMap (localFamily F i) (O F i) (W F i).frame
    (W F i).covers (fun n => ((W F i).opens n).property) h

/-- The chart map, with the original marks forgotten, is epi. -/
theorem actualForgetOnlyMarkCanonicalAffineComparison_epi (h : 2 < 2 * g) (i : J (S := S)) :
    Epi (actualForgetOnlyMarkCanonicalAffineComparison s F h i) := by
  let : Algebra ℂ (A i) := complexAlgebra s i
  exact actualForgetOnlyMarkCanonical_globalImageMap_epi (localFamily F i) (O F i) (W F i).frame
    (W F i).covers (fun n => ((W F i).opens n).property) h

/-- The local images are reached properly and surjectively over the original affine base. -/
theorem actualForgetOnlyMarkCanonicalAffineComparison_properties (h : 2 < 2 * g)
    (i : J (S := S)) :
    IsProper (actualForgetOnlyMarkCanonicalAffineComparison s F h i) ∧
    Surjective (actualForgetOnlyMarkCanonicalAffineComparison s F h i) ∧
    actualForgetOnlyMarkCanonicalAffineComparison s F h i ≫
      actualForgetOnlyMarkCanonicalAffineProjection F i =
        (localFamily F i).prestable.projection := by
  let : Algebra ℂ (A i) := complexAlgebra s i
  have hc := actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over
    (localFamily F i) (O F i) (W F i).frame (W F i).covers
    (fun n => ((W F i).opens n).property) h
  exact ⟨hc.1, hc.2.1, hc.2.2.2.1⟩

private abbrev q := actualForgetOnlyMarkCanonicalAffineProjection F
private abbrev c := actualForgetOnlyMarkCanonicalAffineComparison s F

set_option maxRecDepth 6200 in
set_option maxHeartbeats 7500000 in
-- Use the original marked restriction to compare the independently chosen local frames.
private theorem exists_transition (h : 2 < 2 * g) {i j : J (S := S)} (f : i ⟶ j) :
    ∃ t : (generated F i).image ⟶ (generated F j).image,
      IsPullback t (q F i) (q F j) (stableAffineOpenBaseMap f) ∧
        c s F h i ≫ t = stableFamilyAffineOpenMap F f ≫ c s F h j := by
  let a : A j ⟶ A i :=
    S.presheaf.map (homOfLE (show i.val ≤ j.val from leOfHom f)).op
  let : Algebra (A j) (A i) := a.hom.toAlgebra
  let : Module.Flat (A j) (A i) :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp
      (inferInstanceAs (Flat (stableAffineOpenBaseMap f))))
  let : Algebra ℂ (A j) := complexAlgebra s j
  let : Algebra ℂ (A i) := complexAlgebra s i
  let m := stableFamilyAffineOpenMarkedRestriction F f
  obtain ⟨t, ht, he⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChangeOfMarkedIso
    (localFamily F j) (W F j) (localFamily F i) (W F i) m h
  refine ⟨t, ht, ?_⟩
  exact he.trans (congrArg (· ≫ c s F h j)
    (stableFamilyAffineOpenMap_cartesian F f).isoPullback_hom_fst)

private abbrev transition (h : 2 < 2 * g) {i j : J (S := S)} (f : i ⟶ j) :=
  (exists_transition s F h f).choose

private theorem transition_cartesian (h : 2 < 2 * g) {i j : J (S := S)} (f : i ⟶ j) :
    IsPullback (transition s F h f) (q F i) (q F j) (stableAffineOpenBaseMap f) :=
  (exists_transition s F h f).choose_spec.1

@[reassoc]
private theorem transition_comparison (h : 2 < 2 * g) {i j : J (S := S)} (f : i ⟶ j) :
    c s F h i ≫ transition s F h f = stableFamilyAffineOpenMap F f ≫ c s F h j :=
  (exists_transition s F h f).choose_spec.2

/-- Original affine canonical images with their literal Cartesian restrictions. -/
def actualForgetOnlyMarkCanonicalAffineDiagram (h : 2 < 2 * g) : J (S := S) ⥤ Scheme where
  obj i := (generated F i).image
  map f := transition s F h f
  map_id i := by
    let _ := actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
    apply (cancel_epi (c s F h i)).mp
    rw [transition_comparison, stableFamilyAffineOpenMap_id, Category.id_comp, Category.comp_id]
  map_comp {i j k} f g := by
    let _ := actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
    apply (cancel_epi (c s F h i)).mp
    rw [transition_comparison, stableFamilyAffineOpenMap_comp,
      transition_comparison_assoc, Category.assoc, transition_comparison]

/-- Each transition in the actual affine contraction diagram is Cartesian. -/
theorem actualForgetOnlyMarkCanonicalAffineDiagram_cartesian (h : 2 < 2 * g)
    {i j : J (S := S)} (f : i ⟶ j) :
    IsPullback ((actualForgetOnlyMarkCanonicalAffineDiagram s F h).map f)
      (q F i) (q F j) (stableAffineOpenBaseMap f) := transition_cartesian s F h f

/-- The original curve restriction and contraction commute on every affine inclusion. -/
@[reassoc]
theorem actualForgetOnlyMarkCanonicalAffineDiagram_comparison (h : 2 < 2 * g)
    {i j : J (S := S)} (f : i ⟶ j) :
    c s F h i ≫ (actualForgetOnlyMarkCanonicalAffineDiagram s F h).map f =
      stableFamilyAffineOpenMap F f ≫ c s F h j := transition_comparison s F h f

end WP.AlgebraicGeometry.MarkedCurves
