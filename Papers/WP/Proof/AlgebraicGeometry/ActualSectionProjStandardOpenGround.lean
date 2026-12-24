import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The standard affine chart given by actual global evaluation retains the original
field projection even when the original nonvanishing open is not affine. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry

private theorem openToSpecΓ_cancel {X : Scheme.{0}} (U : X.Opens) {B : CommRingCat.{0}}
    {f g : Spec Γ(X, U) ⟶ Spec B} (h : U.toSpecΓ ≫ f = U.toSpecΓ ≫ g) : f = g := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  obtain ⟨b, rfl⟩ := Spec.map_surjective g
  let E := ΓSpec.adjunction.homEquiv U.toScheme (op B)
  have ha : E (a ≫ U.topIso.inv).op = U.toSpecΓ ≫ Spec.map a := by
    rw [Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp]
    rfl
  have hb : E (b ≫ U.topIso.inv).op = U.toSpecΓ ≫ Spec.map b := by
    rw [Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp]
    rfl
  have he := E.injective (ha.trans (h.trans hb.symm))
  exact congrArg Spec.map ((cancel_mono U.topIso.inv).mp (congrArg Quiver.Hom.unop he))

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {n : ℕ} (s : actualZariskiLinePowerSections O u n)

private abbrev U := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev A := actualZariskiLineSectionRing_grade O u
private abbrev e := actualZariskiLineSectionRing_gradeInclusion O u n s
private theorem e_mem : e O u s ∈ A O u n := ⟨s, rfl⟩
private abbrev p := gradedProjToCoefficients (A O u) ≫ Spec.map (affineGroundConstantsTop q)

set_option maxHeartbeats 3500000 in
-- Evaluate each frame chart over its original ground and glue by the open cover.
/-- The original nonvanishing comparison is the original global evaluation followed by the
standard chart inclusion. -/
theorem actualSectionProjStandardOpen_eval_eq_nonvanishingMap (hn : 0 < n) :
    (U O u s).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) ≫
      Proj.awayι (A O u) (e O u s) (e_mem O u s) hn =
      actualZariskiLineSectionProj_nonvanishingMap O u s hn := by
  apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u s
  intro i
  let V := actualZariskiLinePowerSections_chartOpen O u s i
  let h : V ≤ U O u s := le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i
  rw [actualZariskiLineSectionProj_nonvanishingMap_chart,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc V _ h, ← Spec.map_comp_assoc]
  unfold actualZariskiLineSectionProj_chartMap
  apply congrArg (fun f => V.toSpecΓ ≫ Spec.map f ≫ Proj.awayι (A O u) (e O u s) (e_mem O u s) hn)
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => actualZariskiLineSectionProj_globalEval_chart O u s x i

set_option maxHeartbeats 4200000 in
-- The two affine ground maps agree after the actual nonvanishing comparison.
/-- Global evaluation on a literal standard chart is over the original field projection. -/
theorem actualSectionProjStandardOpen_eval_over (hn : 0 < n) :
    Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) ≫
        Proj.awayι (A O u) (e O u s) (e_mem O u s) hn ≫ p q O u =
      Spec.map (affineGroundConstants q (U O u s)) := by
  apply openToSpecΓ_cancel (U O u s)
  have horiginal := actualSectionProjStandardOpen_eval_eq_nonvanishingMap O u s hn
  have hOver :
      actualZariskiLineSectionProj_nonvanishingMap O u s hn ≫ p q O u = (U O u s).ι ≫ q := by
    apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u s
    intro i
    rw [← Category.assoc, actualZariskiLineSectionProj_nonvanishingMap_chart,
      Scheme.homOfLE_ι_assoc, p, ← Category.assoc]
    rw [actualZariskiLineSectionProj_chartMap_over]
    unfold affineGroundConstantsTop
    rw [Category.assoc, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hK : affineGroundConstants q ⊤ = affineGroundConstantsTop q := by
    rw [affineGroundConstants, affineGroundConstantsTop]
    exact congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  calc
    _ = ((U O u s).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) ≫
        Proj.awayι (A O u) (e O u s) (e_mem O u s) hn) ≫ p q O u := by
      simp only [Category.assoc]
    _ = (U O u s).ι ≫ q := (congrArg (· ≫ p q O u) horiginal).trans hOver
    _ = _ := by
      rw [← affineGroundConstants_restrict q (show U O u s ≤ ⊤ from le_top), hK,
        Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top,
        Category.assoc]
      unfold affineGroundConstantsTop
      rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end WP.AlgebraicGeometry
