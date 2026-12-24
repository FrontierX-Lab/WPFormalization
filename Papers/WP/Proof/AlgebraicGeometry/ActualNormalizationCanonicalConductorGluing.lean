import Papers.WP.Proof.AlgebraicGeometry.ActualModuleDisjointOpenGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationConductorComponentIdeals
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineGlobalGlue
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints

/-! The conductor comparison on the whole original normalization.
Each component comparison is transported through its literal open immersion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [cz : CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [xSep : X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [qProper : IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev C := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev k (j : Fin (n + 1)) := actualNormalizationComponentι q e j
private abbrev v (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)

include q qProper cz e xSep in
omit [IsAlgClosed K] in
private theorem wholeNormalizationSeparated : (C (X := X)).IsSeparated := by
  let : IsFinite (f (X := X)) := actualGenericStalkNormalization_isFinite q e
  exact ⟨by rw [← terminal.comp_from (f (X := X))]; infer_instance⟩

include q qProper cz xSep in
private theorem componentNormalizationSeparated (j : Fin (n + 1)) : (N e j).IsSeparated := by
  let : (C (X := X)).IsSeparated := wholeNormalizationSeparated q e
  exact ⟨by rw [← terminal.comp_from (k q e j)]; infer_instance⟩

omit [IsAlgClosed K] xSep in
private theorem componentGround (j : Fin (n + 1)) :
    (k q e j) ≫ f (X := X) ≫ q = (v e j) ≫ q :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun a : N e j ⟶ X ↦ a ≫ q) (actualNormalizationComponentι_comp_normalization q e j))

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : C (X := X), ActualRelativeCanonicalModuleFrame (f (X := X) ≫ q) y)

/-- The original affine canonical atlas restricted along a genuine
component inclusion of the whole normalization. -/
def actualNormalizationCanonical_componentAtlas (j : Fin (n + 1)) :
    ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y :=
  fun y ↦ Classical.choice
    (exists_actualCanonicalModuleFrame_onOpen (k q e j) (componentGround q e j) (G (k q e j y)))

/-- The original canonical line on the whole normalization twisted by
the actual conductor ideal. -/
def actualNormalizationCanonicalConductorTwist : (C (X := X)).Modules :=
  letI := wholeNormalizationSeparated q e
  homSheaf (C (X := X)) (actualNormalizationConductorIdealModule q)
    (actualCanonicalModuleAtlasLine G)

private abbrev M := (Scheme.Modules.pullback (f (X := X))).obj (actualCanonicalModuleAtlasLine F)
private abbrev P (j : Fin (n + 1)) :=
  (Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)
private abbrev T (j : Fin (n + 1)) : (N e j).Modules :=
  letI := componentNormalizationSeparated q e j
  actualNormalizedComponentConductorTwist q e j
    (actualCanonicalModuleAtlasLine (actualNormalizationCanonical_componentAtlas q e G j))

/-- The pulled original canonical line follows the literal composite
of a component inclusion with the actual normalization map. -/
def actualNormalizationCanonical_componentSource (j : Fin (n + 1)) :
    (Scheme.Modules.pullback (k q e j)).obj (M q F) ≅ P q e F j :=
  let A := actualCanonicalModuleAtlasLine F
  (Scheme.Modules.pullbackComp (k q e j) (f (X := X))).app A ≪≫
    (Scheme.Modules.pullbackCongr (actualNormalizationComponentι_comp_normalization q e j)).app A

set_option maxRecDepth 2750 in
set_option maxHeartbeats 3550000 in
-- Compare the genuine Hom sheaves using both the actual conductor and canonical atlas isomorphisms.
/-- The actual conductor twist restricts along each component open
immersion to the actual twist of that original component. -/
def actualNormalizationCanonical_componentConductorTwistIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (j : Fin (n + 1)) :
    (Scheme.Modules.pullback (k q e j)).obj (actualNormalizationCanonicalConductorTwist q e G) ≅
      T q e G j := by
  let : (C (X := X)).IsSeparated := wholeNormalizationSeparated q e
  let : (N e j).IsSeparated := componentNormalizationSeparated q e j
  let b := k q e j
  let A := actualCanonicalModuleAtlasLine G
  let H := actualNormalizationCanonical_componentAtlas q e G j
  let I := actualNormalizationConductorIdealModule q
  let c := comparison b I A
  let : IsIso c := actualNormalizationConductor_homComparison_isIso q e hNodal hDim b A
  let d := actualNormalizationConductorIdeal_componentIso q e j
  let r := actualCanonicalModuleAtlasLine_openImmersionIso b (componentGround q e j) G H
  exact asIso c ≪≫ homIso (N e j) d r

set_option maxRecDepth 3850 in
set_option maxHeartbeats 6500000 in
-- Glue the verified conductor squares through the genuine disjoint open cover of the normalization.
/-- The actual canonical conductor comparison exists on the entire
original normalization. Its restriction to every original component
is the conductor comparison recovering that component's actual affine
charts and whole original smooth open. -/
theorem exists_actualNormalizationConductorTwist_global
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    letI := componentNormalizationSeparated q e
    let H := actualNormalizationCanonical_componentAtlas q e G
    ∃ (D : ∀ (j : Fin (n + 1)) (y : N e j), ActualNormalizedCanonicalAffineNodalData q e j F (H j) y)
      (Φ : ∀ j, P q e F j ≅ T q e G j),
      (∀ j, iSup (fun y ↦ (D j y).openSet.val) = ⊤) ∧
      (∀ j y, (Scheme.Modules.pullback
        (actualNormalizedCanonicalAffineNodalData_chartMap q e j F (H j) y (D j y))).map (Φ j).hom =
          (actualNormalizedCanonicalAffineNodalData_sheafIso
            q e j F (H j) y (D j y) hNodal hDim).hom) ∧
      (∀ j, (Scheme.Modules.pullback (pullback.fst (v e j) (actualNodalSmoothComplement q).ι)).map
        (Φ j).hom = (actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
          q e j F (H j) hNodal hDim).hom) ∧
      ∃ Ψ : M q F ≅ actualNormalizationCanonicalConductorTwist q e G,
        ∀ j, (Scheme.Modules.pullback (k q e j)).map Ψ.hom =
          (actualNormalizationCanonical_componentSource q e F j ≪≫ Φ j ≪≫
            (actualNormalizationCanonical_componentConductorTwistIso q e G hNodal hDim j).symm).hom := by
  classical
  letI : ∀ j, (N e j).IsSeparated := componentNormalizationSeparated q e
  let H := actualNormalizationCanonical_componentAtlas q e G
  choose D hU Φ hΦ hSmooth using fun j ↦
    exists_actualNormalizedCanonicalConductorTwist_global q e j F (H j) hNodal hDim
  refine ⟨D, Φ, hU, hΦ, hSmooth, ?_⟩
  exact actualModuleIso_glue_of_disjointOpenImmersions (N e) (k q e)
    (actualNormalizationComponentι_iSup_opensRange q e)
    (actualNormalizationComponentι_pairwise_disjoint q e)
    (fun j ↦ actualNormalizationCanonical_componentSource q e F j ≪≫ Φ j ≪≫
      (actualNormalizationCanonical_componentConductorTwistIso q e G hNodal hDim j).symm)

end WP.AlgebraicGeometry.MarkedCurves
