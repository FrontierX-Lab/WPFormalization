import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAlongNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase

/-! The actual adjunction of each marked point is equivariant under marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

open WP.Geometry.ModuleHomSheaf

variable {g n : ℕ}

open WP.Geometry.SectionConormal.Comparison Sections
variable {R : Type} [CommRing R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)

theorem separated : F.prestable.curve.IsSeparated := by
  let _ := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

def atlas (x : F.prestable.curve) :
    ActualRelativeCanonicalModuleFrame F.prestable.projection x := by
  let _ := F.prestable.proper
  let _ := F.prestable.flat
  let _ := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.prestable.projection
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x

set_option maxHeartbeats 1400000 in
-- Compare with the original canonical atlas used at the definition of marked adjunction.
theorem marked_along :
    letI := separated F
    Along (atlas F) (F.prestable.marks i) (marked F i).hom := by
  let _ := F.prestable.proper
  let _ := F.prestable.flat
  let _ := F.prestable.lfp
  let _ : F.prestable.curve.IsSeparated := by
    refine ⟨?_⟩
    rw [← terminal.comp_from F.prestable.projection]
    infer_instance
  let _ := stableMarked_section_isClosedImmersion F i
  let _ := actualStableMarkedCartierSheaf_locallyFree_over_any_base F i
  let J := F.prestable.smoothMarks i
  let _ : IsOpenImmersion J.j := J.open_j
  let _ : Smooth (J.j ≫ F.prestable.projection) := J.smooth
  let C := actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.prestable.projection
    (fun K _ f => (F.prestable.geometricFibres K f).nodal)
  intro x U hU hx s
  exact (exists_iso C (F.prestable.marks i) (F.prestable.section_eq i)
    (actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F i) J.j (by
      rintro _ ⟨x, rfl⟩
      exact ⟨J.sectionLift x, congrArg (fun a => a x) J.factor⟩)).choose_spec hU hx s

variable {F} {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

set_option maxHeartbeats 1300000 in
-- Compare the canonical atlases before identifying the actual line objects.
theorem family (a : G ⟶ F) :
    let u := F.prestable.marks i
    let v := G.prestable.marks i
    let e : v ≫ a.iso.hom = 𝟙 _ ≫ u := (a.marks i).trans (Category.id_comp _).symm
    conormalMap u v a.iso.hom (𝟙 _) e ≫ (marked G i).hom =
      (Scheme.Modules.pullback (𝟙 _)).map (marked F i).hom ≫ induced u v a.iso.hom (𝟙 _) e
        (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := G) a).hom := by
  intro u v e
  let _ := separated F
  let _ := separated G
  let b := actualCanonicalModuleAtlasLine_familyIso a.iso a.hom_over (atlas F) (atlas G)
  have hb : Preserves (atlas F) (atlas G) a.iso.hom b.hom := by
    intro y U V hU hp hV j l k x
    exact actualValuationAtlasDerivative_familyIso (atlas F) a.iso a.hom_over (atlas G)
      hU hp hV j l k x
  exact natural (atlas F) (atlas G) u v a.iso.hom (𝟙 _) e b.hom hb
    (marked F i).hom (marked_along F i) (marked G i).hom (marked_along G i)

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
