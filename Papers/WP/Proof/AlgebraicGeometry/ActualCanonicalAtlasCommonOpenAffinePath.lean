import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenPullbackSections

/-! The existing whole common-open comparison, read in the two
literal composite affine pullback paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y S : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)
  {T : CommRingCat.{0}} (k : Spec T ⟶ S)

/-- The exact canonical atlas chosen in the existing whole common
open comparison. -/
def actualCanonicalAtlas_commonOpenFrames (s : S) :
    ActualRelativeCanonicalModuleFrame (i ≫ f ≫ p) s :=
  Classical.choice (exists_actualCanonicalModuleFrame_onOpen i rfl (G (i s)))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1850000 in
-- Open the existing definition to identify its literal composite pullback map.
/-- The whole common-open comparison gives, on an actual affine
chart, the same morphism as its exact two composite open comparisons. -/
theorem actualCanonicalAtlas_compareOnCommonOpen_affinePath :
    let MF := actualCanonicalModuleAtlasLine F
    let MG := actualCanonicalModuleAtlasLine G
    let H := actualCanonicalAtlas_commonOpenFrames f i G
    let EF := actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (Category.assoc i f p) F H
    let EG := actualCanonicalModuleAtlasLine_openImmersionIso i (rfl : i ≫ (f ≫ p) = _) G H
    ((Scheme.Modules.pullbackComp k (i ≫ f)).app MF).symm ≪≫
      (Scheme.Modules.pullback k).mapIso ((Scheme.Modules.pullbackComp i f).app MF).symm ≪≫
      (Scheme.Modules.pullback k).mapIso (actualCanonicalAtlas_compareOnCommonOpen f i F G) ≪≫
      (Scheme.Modules.pullbackComp k i).app MG = actualCommonOpenAffineComparison f i k EF EG := by
  let MF := actualCanonicalModuleAtlasLine F
  let MG := actualCanonicalModuleAtlasLine G
  let H := actualCanonicalAtlas_commonOpenFrames f i G
  let EF := actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (Category.assoc i f p) F H
  let EG := actualCanonicalModuleAtlasLine_openImmersionIso i (rfl : i ≫ (f ≫ p) = _) G H
  let J := (Scheme.Modules.pullbackComp i f).app MF
  let Fk := Scheme.Modules.pullback k
  have h : actualCanonicalAtlas_compareOnCommonOpen f i F G = J ≪≫ EF ≪≫ EG.symm := rfl
  change ((Scheme.Modules.pullbackComp k (i ≫ f)).app MF).symm ≪≫ Fk.mapIso J.symm ≪≫
    Fk.mapIso (actualCanonicalAtlas_compareOnCommonOpen f i F G) ≪≫
      (Scheme.Modules.pullbackComp k i).app MG = _
  rw [h, ← Iso.trans_assoc (Fk.mapIso J.symm)]
  rw [← Fk.mapIso_trans, Iso.symm_self_id_assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
