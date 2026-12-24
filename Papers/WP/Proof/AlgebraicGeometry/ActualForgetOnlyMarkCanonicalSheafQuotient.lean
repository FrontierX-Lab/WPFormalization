import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The actual canonical contraction is a topological quotient and identifies
its structure sheaf with the direct image of the original structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev hunit (i j : Fin m) := (actualOpenFrameTransition O A i j).isUnit
private abbrev W := actualZariskiLineSectionProj_generatedOpen O (u F O A)
private abbrev f := actualZariskiLineSectionProj_generatedMap O (u F O A) (hunit F O A)
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F) (hunit F O A)

set_option maxRecDepth 4400 in
set_option maxHeartbeats 4600000 in
-- Carry the chart section comparison across the original isomorphisms to the full image.
/-- The canonical closed image carries the original quotient topology and its
open-section maps are isomorphisms on the whole original Noetherian family. -/
theorem actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
    IsQuotientMap c ∧ ∀ U : (a F O A).image.Opens, IsIso (c.app U) := by
  let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
  let d := actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange
  obtain ⟨hc, hs, hFactor, _, _⟩ :=
    actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F O A hO hAff hRange
  let : IsProper c := hc
  let : IsProper (p F) := F.prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  have hW : W F O A = ⊤ :=
    actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  let : IsIso (W F O A).ι := by rw [hW, ← Scheme.topIso_hom]; infer_instance
  have ha (i : Fin m) : IsAffineOpen (⊤ ⊓ O i) := by simpa only [top_inf_eq] using hAff i
  have hab (i j : Fin m) : IsAffineOpen (⊤ ⊓ (O i ⊓ O j)) := by
    simpa only [top_inf_eq] using (hAff i).inf (hAff j)
  let e := actualAffineSectionRing_groundProjIso (p F) O (u F O A)
  let : IsProper (a F O A) := (actualAffineSectionProj_generatedMap_proper_surjective O (u F O A)
    ha hab (hunit F O A) (p F) hW).1
  have hr : f F O A = a F O A ≫ e.hom := by
    change f F O A = (f F O A ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : QuasiCompact (f F O A) := hr.symm ▸ (inferInstance : QuasiCompact (a F O A ≫ e.hom))
  let : IsIso (a F O A).imageι :=
    actualAffineSectionProj_generatedImage_isIso O (u F O A) (hunit F O A) ha hab (p F)
  have hIso (U : (a F O A).image.Opens) : IsIso ((d ≫ inv (a F O A).imageι).app U) := by
    change IsIso (((inv (W F O A).ι ≫ f F O A ≫ e.inv) ≫ inv (a F O A).imageι).app U)
    simp only [Scheme.Hom.comp_app]
    let : IsIso ((f F O A).app (e.inv ⁻¹ᵁ ((inv (a F O A).imageι) ⁻¹ᵁ U))) :=
      actualZariskiLineSectionProj_generatedMap_app_isIso O (u F O A) (hunit F O A) ha hab _
    infer_instance
  have hd : c = d ≫ inv (a F O A).imageι := by
    apply (cancel_mono (a F O A).imageι).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hFactor
  refine ⟨c.isClosedMap.isQuotientMap c.continuous hs.1, ?_⟩
  intro U
  change IsIso (c.app U)
  rw [hd]
  exact hIso U

end WP.AlgebraicGeometry.MarkedCurves
