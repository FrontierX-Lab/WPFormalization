import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationOnWholeSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFramesOnOpen

/-! The original canonical module and the normalized canonical module
have the same genuine restriction over the original smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y U : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} (f : Y ⟶ X)
  (i : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)

set_option maxHeartbeats 1100000 in
-- Compare both actual pullbacks to the same canonical atlas on the original common open.
/-- On a genuine common open over the original affine ground, the
pulled-back original canonical atlas and the other canonical atlas
give the same original line. -/
def actualCanonicalAtlas_compareOnCommonOpen :
    (Scheme.Modules.pullback i).obj
        ((Scheme.Modules.pullback f).obj (actualCanonicalModuleAtlasLine F)) ≅
      (Scheme.Modules.pullback i).obj (actualCanonicalModuleAtlasLine G) := by
  let q := i ≫ f ≫ p
  let _ : U.IsSeparated := ⟨by rw [← terminal.comp_from i]; infer_instance⟩
  let H (u : U) : ActualRelativeCanonicalModuleFrame q u :=
    Classical.choice (exists_actualCanonicalModuleFrame_onOpen i rfl (G (i u)))
  exact (Scheme.Modules.pullbackComp i f).app (actualCanonicalModuleAtlasLine F) ≪≫
    actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (Category.assoc _ _ _) F H ≪≫
    (actualCanonicalModuleAtlasLine_openImmersionIso i rfl G H).symm

section Nodal

variable {K : Type} [Field K] [CharZero K] {C : Scheme.{0}} [C.IsSeparated]
  [IsReduced C] [AlgebraicGeometry.IsNoetherian C] {q : C ⟶ Spec (CommRingCat.of K)}
  [LocallyOfFiniteType q] {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent C) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev S := actualNodalSmoothComplement q
private abbrev smoothι := pullback.fst (v e j) (S (q := q)).ι

set_option maxHeartbeats 1500000 in
-- Paste the true normalization pullback with the original joint canonical frames.
/-- On the whole original smooth part of the actual normalized
component, the original and normalized canonical lines agree. -/
def actualNormalizedCanonical_compareOnOriginalSmoothComplement
    [(N e j).IsSeparated]
    (A : ∀ x : C, ActualRelativeCanonicalModuleFrame q x)
    (B : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y) :
    let u := smoothι (q := q) e j
    (Scheme.Modules.pullback u).obj
        ((Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine A)) ≅
      (Scheme.Modules.pullback u).obj (actualCanonicalModuleAtlasLine B) := by
  let f := v e j
  let T := S (q := q)
  let u := smoothι (q := q) e j
  let w := pullback.snd f T.ι
  let _ : IsOpenImmersion w := actualNormalizedComponent_openImmersion_overSmoothComplement q e j
  let _ : IsOpenImmersion (u ≫ f) := (show u ≫ f = w ≫ T.ι from pullback.condition).symm ▸
    inferInstanceAs (IsOpenImmersion (w ≫ T.ι))
  exact actualCanonicalAtlas_compareOnCommonOpen f u A B

end Nodal

end WP.AlgebraicGeometry.MarkedCurves
