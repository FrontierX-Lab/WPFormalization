import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSheafQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionMorphismDescent

/-! Descent along the glued canonical contraction over a locally Noetherian base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev J := S.affineOpens
private abbrev D := actualForgetOnlyMarkCanonicalAffineDiagram s F h
private abbrev c := actualForgetOnlyMarkCanonicalAffineComparison s F h
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev a := stableFamilyAffineOpenTotal F

variable {Z : Scheme.{0}} (m : F.prestable.curve ⟶ Z)
    (hm : ∀ x y, q s F h x = q s F h y → m x = m y)

set_option maxRecDepth 4100 in
set_option maxHeartbeats 4000000 in
-- Compare the local quotient with the same canonical frames used for the glued family.
include hm in
private theorem localDesc (i : J (S := S)) :
    ∃ v : (D s F h).obj i ⟶ Z, c s F h i ≫ v = a F i ≫ m := by
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let G := stableFamilyAffineOpen F i
  let W := actualStableCanonicalFiniteFrames_arbitraryBase G
  let O := fun n : Fin W.size => (W.opens n).val
  obtain ⟨hQ, hA⟩ := actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    G O W.frame W.covers (fun n => (W.opens n).property) h
  apply actualContraction_exists_morphism_desc (c s F h i) hQ hA
  intro x y he
  apply hm
  change (stableFamilyAffineOpenTotal F i ≫ q s F h) x =
    (stableFamilyAffineOpenTotal F i ≫ q s F h) y
  rw [actualForgetOnlyMarkCanonicalAffineGluedComparison_chart]
  exact congrArg (fun z => colimit.ι (D s F h) i z) he

omit [IsLocallyNoetherian S] in
private theorem total_ext {u v : F.prestable.curve ⟶ Z}
    (e : ∀ i, a F i ≫ u = a F i ≫ v) : u = v := by
  let C : F.prestable.curve.OpenCover := S.directedAffineCover.pullback₁ F.prestable.projection
  apply C.hom_ext
  intro i
  let k : C.X i ⟶ (stableFamilyAffineOpen F i).prestable.curve :=
    pullback.lift (pullback.fst F.prestable.projection i.val.ι)
      (pullback.snd F.prestable.projection i.val.ι ≫ i.property.isoSpec.hom)
      (by rw [Category.assoc, i.property.isoSpec_hom_fromSpec]; exact pullback.condition)
  have hk : k ≫ a F i = C.f i := pullback.lift_fst _ _ _
  rw [← hk, Category.assoc, Category.assoc, e]

set_option maxRecDepth 4100 in
set_option maxHeartbeats 4000000 in
-- The two colimit computations unfold all the affine restriction maps.
include hm in
/-- Morphisms constant on the point fibres descend uniquely, without assuming
that the locally Noetherian base or the total space is reduced. -/
theorem actualForgetOnlyMarkCanonicalGlued_existsUnique_desc :
    ∃! u : actualForgetOnlyMarkCanonicalAffineGlued s F h ⟶ Z, q s F h ≫ u = m := by
  choose v hv using localDesc s F h m hm
  have hw {i j : J (S := S)} (f : i ⟶ j) : (D s F h).map f ≫ v j = v i := by
    let _ : Epi (c s F h i) := actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
    apply (cancel_epi (c s F h i)).mp
    rw [← Category.assoc, actualForgetOnlyMarkCanonicalAffineDiagram_comparison,
      Category.assoc, hv, hv, ← Category.assoc, stableFamilyAffineOpenMap_total]
  let C : Cocone (D s F h) := {
    pt := Z
    ι := { app := v
           naturality := by
             intro i j f
             exact (hw f).trans (Category.comp_id _).symm } }
  let u := colimit.desc (D s F h) C
  have hu : q s F h ≫ u = m := by
    apply total_ext F
    intro i
    have he : colimit.ι (D s F h) i ≫ u = v i := colimit.ι_desc C i
    rw [← Category.assoc, actualForgetOnlyMarkCanonicalAffineGluedComparison_chart,
      Category.assoc, he, hv]
  let _ : Epi (q s F h) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi s F h
  exact ⟨u, hu, fun _ he => (cancel_epi (q s F h)).mp (he.trans hu.symm)⟩

end WP.AlgebraicGeometry.MarkedCurves
