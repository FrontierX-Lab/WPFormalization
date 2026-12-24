import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFramePasting

/-! A frame on a marked cotangent can be pulled through any actual common
marked isomorphism. Its comparison unit commutes with a change of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T U : Scheme.{0}} {g n : ℕ}

theorem unit_pull {M : S.Modules} {N : T.Modules}
    (w : T ⟶ S) (a b : unit S ≅ M) (a' b' : unit T ≅ N)
    (f : (Scheme.Modules.pullback w).obj M ⟶ N)
    (ha : sectionImage w a.hom ≫ f = a'.hom) (hb : sectionImage w b.hom ≫ f = b'.hom) :
    w.appTop (unitIsoCoefficient (a ≪≫ b.symm)).val =
      (unitIsoCoefficient (a' ≪≫ b'.symm)).val := by
  rw [← framePullback_scalar]
  apply congrArg (fun u => (unitIsoCoefficient u).val)
  apply Iso.ext
  apply (cancel_mono b'.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc (obj := T.Modules),
    Iso.inv_hom_id, Category.comp_id]
  rw [← hb, ← ha]
  change (framePullback w a).hom ≫ (framePullback w b).inv ≫
    (framePullback w b).hom ≫ f = (framePullback w a).hom ≫ f
  rw [Iso.inv_hom_id_assoc]

def inducedFrame (F : StableMarkedCurveFamily B g n) (s : S ⟶ B) (k : Fin n)
    (r : unit B ≅ markedCotangent F k) : unit S ≅ markedCotangent (cartesianStableFamily F s) k :=
  framePullback s r ≪≫ @asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap F s k)
    (stableMarkedCotangent_baseChangeMap_isIso F s k)

variable {F : StableMarkedCurveFamily B g n} {G : StableMarkedCurveFamily C g n}
    {s : S ⟶ B} {t : S ⟶ C} (e : cartesianStableFamily F s ⟶ cartesianStableFamily G t)
    (k : Fin n) (r : unit B ≅ markedCotangent F k) (u : unit C ≅ markedCotangent G k)

theorem transition_induced :
    markedCotangentTransition e k r u = unitIsoCoefficient
      ((inducedFrame F s k r ≪≫ stableMarkedCotangent_iso e k) ≪≫
        (inducedFrame G t k u).symm) := by
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  simp only [inducedFrame, markedCotangentOnSpan,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc (obj := S.Modules)]

theorem induced_action :
    (inducedFrame F s k r ≪≫ stableMarkedCotangent_iso e k).hom =
      (framePullback s r).hom ≫ conormalMap (F.prestable.marks k)
        ((cartesianStableFamily G t).prestable.marks k)
        (e.iso.inv ≫ pullback.fst F.prestable.projection s) s (by
          rw [← Category.assoc, show _ ≫ e.iso.inv = _ from e.symm.marks k]
          exact cartesianMarks_fst _ _ _ F.prestable.section_eq k) := by
  simp only [Iso.trans_hom, inducedFrame, stableMarkedCotangent_iso,
    asIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc (obj := S.Modules)]
  unfold stableMarkedCotangent_baseChangeMap
  unfold markedCotangent
  rw [conormal_post]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
