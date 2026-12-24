import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! The actual affine overlap pullback compares the literal paths of
both canonical modules through the original scheme maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S Z V : Scheme.{0}}
  (f : Y ⟶ X) (u : Z ⟶ Y) (l : V ⟶ Z) (i : S ⟶ Y) (w : V ⟶ S)
  (h : w ≫ i = l ≫ u)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2000000 in
-- Identify both triple scheme inverse images through their literal composite maps.
/-- The actual inverse-image path iso on an original pulled-back
canonical module is compatible with both composite pullbacks. -/
theorem actualCanonicalAtlas_overlap_sourcePath (M : X.Modules) :
    (inverseImagePathIso u l i w h).app ((Scheme.Modules.pullback f).obj M) ≪≫
      (Scheme.Modules.pullback l).mapIso ((Scheme.Modules.pullbackComp u f).app M) ≪≫
      (Scheme.Modules.pullbackComp l (u ≫ f)).app M =
    (Scheme.Modules.pullback w).mapIso ((Scheme.Modules.pullbackComp i f).app M) ≪≫
      (Scheme.Modules.pullbackComp w (i ≫ f)).app M ≪≫
      (Scheme.Modules.pullbackCongr (congrArg (fun m ↦ m ≫ f) h)).app M := by
  let L := Scheme.Modules.pullback l
  let W := Scheme.Modules.pullback w
  let P := (Scheme.Modules.pullback f).obj M
  let C₀ := (Scheme.Modules.pullbackComp w i).app P
  let C₁ := (Scheme.Modules.pullbackComp l u).app P
  let D₀ := (Scheme.Modules.pullbackComp (w ≫ i) f).app M
  let D₁ := (Scheme.Modules.pullbackComp (l ≫ u) f).app M
  let E₀ := (Scheme.Modules.pullbackCongr h).app P
  let E₁ := (Scheme.Modules.pullbackCongr (congrArg (fun m ↦ m ≫ f) h)).app M
  have hL : L.mapIso ((Scheme.Modules.pullbackComp u f).app M) ≪≫
      (Scheme.Modules.pullbackComp l (u ≫ f)).app M = C₁ ≪≫ D₁ := by
    apply Iso.ext
    exact pullbackComp_assoc l u f M
  have hW : W.mapIso ((Scheme.Modules.pullbackComp i f).app M) ≪≫
      (Scheme.Modules.pullbackComp w (i ≫ f)).app M = C₀ ≪≫ D₀ := by
    apply Iso.ext
    exact pullbackComp_assoc w i f M
  have hE : E₀ ≪≫ D₁ = D₀ ≪≫ E₁ := by
    apply Iso.ext
    exact pullbackComp_congr_left h f M
  change (C₀ ≪≫ E₀ ≪≫ C₁.symm) ≪≫ L.mapIso ((Scheme.Modules.pullbackComp u f).app M) ≪≫
      (Scheme.Modules.pullbackComp l (u ≫ f)).app M = _
  rw [hL, ← Iso.trans_assoc (W.mapIso ((Scheme.Modules.pullbackComp i f).app M)), hW]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [hE]

set_option maxHeartbeats 1450000 in
-- The actual target path needs only the two composite inverse images.
/-- The actual inverse-image path iso on the normalized canonical
module resolves to its actual composite target pullback. -/
theorem actualCanonicalAtlas_overlap_targetPath (M : Y.Modules) :
    ((inverseImagePathIso u l i w h).app M).symm ≪≫ (Scheme.Modules.pullbackComp w i).app M =
      (Scheme.Modules.pullbackComp l u).app M ≪≫ (Scheme.Modules.pullbackCongr h.symm).app M := by
  let C₀ := (Scheme.Modules.pullbackComp w i).app M
  let C₁ := (Scheme.Modules.pullbackComp l u).app M
  let E := (Scheme.Modules.pullbackCongr h).app M
  have hE : E.symm = (Scheme.Modules.pullbackCongr h.symm).app M := by
    have aux {a b : V ⟶ Y} (e : a = b) :
        ((Scheme.Modules.pullbackCongr e).app M).symm = (Scheme.Modules.pullbackCongr e.symm).app M := by
      subst b
      rfl
    exact aux h
  change (C₁ ≪≫ E.symm ≪≫ C₀.symm) ≪≫ C₀ = C₁ ≪≫ (Scheme.Modules.pullbackCongr h.symm).app M
  simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, hE]

end WP.AlgebraicGeometry.MarkedCurves
