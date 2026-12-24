import Papers.WP.Proof.AlgebraicGeometry.ActualOpenRestrictionPullbackCoherence
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! The actual over-site Hom restriction is the stock iterated module
pullback in the original open path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M N : X.Modules)

/-- Read a genuine local Hom section as a morphism of the two original
pullback modules on its actual open subscheme. -/
def actualHomSectionPullback (U : X.Opens) : HomSection X M N U ≃
    ((Scheme.Modules.pullback U.ι).obj M ⟶ (Scheme.Modules.pullback U.ι).obj N) :=
  (homSectionSchemeEquiv X M N U).trans (Iso.homCongr
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M)
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N))

/-- The pullback interpretation of a globally defined morphism on an
actual open is its genuine original inverse image on that open. -/
theorem actualHomSectionPullback_over (U : X.Opens) (a : M ⟶ N) :
    actualHomSectionPullback M N U (a.over U) = (Scheme.Modules.pullback U.ι).map a := by
  let E := Scheme.Modules.restrictFunctorIsoPullback U.ι
  change E.inv.app M ≫ (homSectionSchemeEquiv X M N U) (a.over U) ≫ E.hom.app N = _
  rw [homSectionSchemeEquiv_over, E.hom.naturality, Iso.inv_hom_id_app_assoc]


/-- The exact pullback path from the smaller original open into the
original larger open of the ambient scheme. -/
def actualOpenInclusionPullbackPath {U V : X.Opens} (h : V ≤ U) :
    Scheme.Modules.pullback V.ι ≅
      Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (X.homOfLE h) :=
  Scheme.Modules.pullbackCongr (Scheme.homOfLE_ι X h).symm ≪≫
    (Scheme.Modules.pullbackComp (X.homOfLE h) U.ι).symm

private def iteratedOpenRestrictionPullback {U V : X.Opens} (h : V ≤ U) :
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor (X.homOfLE h) ≅
      Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (X.homOfLE h) :=
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι) _ ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback (X.homOfLE h))

set_option maxRecDepth 2250 in
set_option maxHeartbeats 2500000 in
-- The two actual comparisons agree by their composition and equality laws.
private theorem actualOpenInclusionPullbackPath_normalize {U V : X.Opens} (h : V ≤ U) :
    nestedRestrictionIso X h ≪≫ iteratedOpenRestrictionPullback h =
      Scheme.Modules.restrictFunctorIsoPullback V.ι ≪≫ actualOpenInclusionPullbackPath h := by
  let d := X.homOfLE h
  let c := Scheme.homOfLE_ι X h
  let R := Scheme.Modules.restrictFunctorCongr c.symm
  let C := Scheme.Modules.restrictFunctorComp d U.ι
  let Q := Scheme.Modules.pullbackCongr c.symm
  let P := Scheme.Modules.pullbackComp d U.ι
  let E := iteratedOpenRestrictionPullback h
  let S := Scheme.Modules.restrictFunctorIsoPullback V.ι
  have h₁ := actualOpenRestrictionPullbackIso_comp d U.ι
  have h₂ := actualOpenRestrictionPullbackIso_congr c.symm
  have H : C.hom ≫ E.hom ≫ P.hom = (Scheme.Modules.restrictFunctorIsoPullback (d ≫ U.ι)).hom := by
    simpa only [E, iteratedOpenRestrictionPullback, Iso.trans_hom, Category.assoc,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom] using h₁
  change (R ≪≫ C) ≪≫ E = S ≪≫ Q ≪≫ P.symm
  apply Iso.ext
  apply (cancel_mono P.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [H]
  exact h₂

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2500000 in
-- Normalize both genuine local endpoints, then use naturality of the restriction comparison.
/-- The actual Hom-section restriction is the original pullback
of its morphism through the stock smaller-open path. -/
theorem actualHomSectionPullback_restrict {U V : X.Opens} (h : V ≤ U)
    (t : HomSection X M N U) :
    actualHomSectionPullback M N V (restrict X M N h t) =
      (actualOpenInclusionPullbackPath h).hom.app M ≫
      (Scheme.Modules.pullback (X.homOfLE h)).map (actualHomSectionPullback M N U t) ≫
      (actualOpenInclusionPullbackPath h).inv.app N := by
  let d := X.homOfLE h
  let R := Scheme.Modules.restrictFunctor d
  let P := Scheme.Modules.pullback d
  let J := nestedRestrictionIso X h
  let E := iteratedOpenRestrictionPullback h
  let C := actualOpenInclusionPullbackPath h
  let S := Scheme.Modules.restrictFunctorIsoPullback V.ι
  let A := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let B := Scheme.Modules.restrictFunctorIsoPullback d
  let s := homSectionSchemeEquiv X M N U t
  have hM : S.inv.app M ≫ J.hom.app M = C.hom.app M ≫ E.inv.app M := by
    have he := congrArg (fun k ↦ k.hom.app M) (actualOpenInclusionPullbackPath_normalize h)
    change J.hom.app M ≫ E.hom.app M = S.hom.app M ≫ C.hom.app M at he
    apply (cancel_mono (E.hom.app M)).1
    rw [Category.assoc, he, Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hN : J.inv.app N ≫ S.hom.app N = E.hom.app N ≫ C.inv.app N := by
    have he := congrArg (fun k ↦ k.hom.app N) (actualOpenInclusionPullbackPath_normalize h)
    change J.hom.app N ≫ E.hom.app N = S.hom.app N ≫ C.hom.app N at he
    apply (cancel_mono (C.hom.app N)).1
    rw [Category.assoc, ← he, Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hn : E.inv.app M ≫ R.map s ≫ E.hom.app N =
      P.map (A.inv.app M ≫ s ≫ A.hom.app N) := by
    change (B.inv.app ((Scheme.Modules.pullback U.ι).obj M) ≫ R.map (A.inv.app M)) ≫
      R.map s ≫ (R.map (A.hom.app N) ≫ B.hom.app ((Scheme.Modules.pullback U.ι).obj N)) = _
    simp only [Category.assoc, ← R.map_comp_assoc]
    rw [B.hom.naturality, Iso.inv_hom_id_app_assoc]
  change S.inv.app M ≫ homSectionSchemeEquiv X M N V (restrict X M N h t) ≫ S.hom.app N =
    C.hom.app M ≫ P.map (A.inv.app M ≫ s ≫ A.hom.app N) ≫ C.inv.app N
  calc
    _ = S.inv.app M ≫ (J.hom.app M ≫ R.map s ≫ J.inv.app N) ≫ S.hom.app N :=
      congrArg (fun a : (Scheme.Modules.restrictFunctor V.ι).obj M ⟶
          (Scheme.Modules.restrictFunctor V.ι).obj N ↦ S.inv.app M ≫ a ≫ S.hom.app N)
        (homSectionSchemeEquiv_restrict X M N h t)
    _ = (S.inv.app M ≫ J.hom.app M) ≫ R.map s ≫ (J.inv.app N ≫ S.hom.app N) := by
      simp only [Category.assoc (obj := V.toScheme.Modules)]
    _ = (C.hom.app M ≫ E.inv.app M) ≫ R.map s ≫ (J.inv.app N ≫ S.hom.app N) :=
      congrArg (fun a ↦ a ≫ R.map s ≫ (J.inv.app N ≫ S.hom.app N)) hM
    _ = (C.hom.app M ≫ E.inv.app M) ≫ R.map s ≫ (E.hom.app N ≫ C.inv.app N) :=
      congrArg (fun a ↦ (C.hom.app M ≫ E.inv.app M) ≫ R.map s ≫ a) hN
    _ = C.hom.app M ≫ (E.inv.app M ≫ R.map s ≫ E.hom.app N) ≫ C.inv.app N := by
      simp only [Category.assoc (obj := V.toScheme.Modules)]
    _ = _ := congrArg (fun a ↦ C.hom.app M ≫ a ≫ C.inv.app N) hn

end WP.AlgebraicGeometry.MarkedCurves
