import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneEndomorphismUnit

/-! Adjunction and scalar endomorphisms for actual marked cotangent lines. -/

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

def scalarEnd {S : Scheme.{0}} (F : StableMarkedCurveFamily S g n) (i : Fin n) :
    homSheaf S (markedCotangent F i) (markedCotangent F i) ≅ unit S := by
  choose U hU e using fun x : S =>
    actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F i (F.prestable.marks i x)
  let V (x : S) := F.prestable.marks i ⁻¹ᵁ (U x).val
  have hV : iSup V = ⊤ :=
    top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩)
  let f (x : S) : (markedCotangent F i).restrict (V x).ι ≅ unit (V x).toScheme :=
    frame (F.prestable.marks i) (e x).some (V x) le_rfl
  exact actualRankOneEndomorphismUnitIso (markedCotangent F i) V hV (fun x =>
    (Scheme.Modules.overEquiv (V x)).fullyFaithfulFunctor.preimageIso
      ((Scheme.Modules.overFunctorEquiv (V x)).app (markedCotangent F i) ≪≫ f x ≪≫
        (Scheme.Modules.restrictUnitIso (V x).ι).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (V x)).app (unit S)).symm))

variable {R : Type} [CommRing R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)

set_option maxHeartbeats 1400000 in
-- The original canonical atlas is selected from the nodal fibres of the whole stable family.
def marked :
    markedCotangent F i ≅ (Scheme.Modules.pullback (F.prestable.marks i)).obj
      (actualStableCanonicalModuleLine_arbitraryBase F) := by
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
  exact (exists_iso C (F.prestable.marks i) (F.prestable.section_eq i)
    (actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F i) J.j (by
      rintro _ ⟨x, rfl⟩
      exact ⟨J.sectionLift x, congrArg (fun a => a x) J.factor⟩)).choose

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
