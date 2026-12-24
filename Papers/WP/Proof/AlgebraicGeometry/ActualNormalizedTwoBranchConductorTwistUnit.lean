import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedTwoBranchProjectiveLine
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineTwoEndpointLogarithmicUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-! Actual two-branch rational normalizations have trivial unmarked logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev P := projectiveLine K
private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := (ν e j ≫ i e j) ≫ q
private abbrev d := actualNormalizedComponentConductorι q e j

omit [IsAlgClosed K] [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
include q in
private theorem normSeparated : (N e j).IsSeparated := by
  let : IsFinite (ν e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  let : IsProper (r q e j) := inferInstanceAs (IsProper ((ν e j ≫ i e j) ≫ q))
  exact ⟨by rw [← terminal.comp_from (r q e j)]; infer_instance⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem lineSeparated : (P (K := K)).IsSeparated := by
  let := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  exact ⟨by rw [← terminal.comp_from (lineStructureMorphism K)]; infer_instance⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem lineChartAt (y : P (K := K)) :
    ∃ b, y ∈ (actualProjectiveLineCotangentChart K b).originalOpen := by
  let U (b : Bool) := (actualProjectiveLineCotangentChart K b).originalOpen
  have h : iSup U = ⊤ := (lineTwoChartCover K).iSup_opensRange
  have hy : y ∈ iSup U := by rw [h]; exact Set.mem_univ y
  exact Opens.mem_iSup.mp hy

private def lineFrames (y : P (K := K)) :
    ActualRelativeCanonicalModuleFrame (lineStructureMorphism K) y :=
  let b := (lineChartAt y).choose
  let F := actualProjectiveLineCotangentChart K b
  { ring := F.ring
    ground := F.ground
    toOriginal := F.toOriginal
    openImmersion := F.openImmersion
    point := (lineChartAt y).choose_spec
    projection_eq := F.projection_eq
    line := F.line
    frame := F.frame }

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2400000 in
-- Form the genuine original ideal and canonical base-change comparisons along one isomorphism.
/-- For the actual normalized component, two original conductor branches and genus zero
trivialize the canonical conductor twist, using the same original component and divisor. -/
def actualNormalizedTwoBranchConductorTwistUnitIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hGenus : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hBranches : Nat.card (originalNormalizedSpecialPoints q e
      (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ X)) j) = 2)
    (F : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (r q e j) y) :
    letI := normSeparated q e j
    actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine F) ≅
      unit (N e j) := by
  letI := normSeparated q e j
  letI := lineSeparated (K := K)
  let normalized := exists_actualNormalizedTwoBranchProjectiveLine q e j hNodal hDim
    hGenus hBranches
  let E := normalized.choose
  have hE : E.hom ≫ lineStructureMorphism K = r q e j := normalized.choose_spec.1
  have hD := normalized.choose_spec.2
  let f := E.inv
  let v := d q e j ≫ E.hom
  let M := actualCanonicalModuleAtlasLine F
  let L := actualNormalizedComponentConductorTwist q e j M
  let _ : IsReduced (actualNormalizedComponentConductor q e j) :=
    actualNormalizedComponentConductor_isReduced q e j hNodal
  let _ : IsClosedImmersion v := inferInstanceAs (IsClosedImmersion (d q e j ≫ E.hom))
  have hCart : IsPullback v (𝟙 _) f (d q e j) := by
    apply IsPullback.of_vert_isIso
    constructor
    change (d q e j ≫ E.hom) ≫ E.inv = 𝟙 _ ≫ d q e j
    simp only [Category.assoc, E.hom_inv_id, Category.comp_id, Category.id_comp]
  have hIdeal : v.ker = (d q e j).ker.comap f := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← hCart.isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso]
  let α := beta (d q e j) v f (𝟙 _) hCart.w
  let _ : IsIso α := cartierBeta_isIso_of_regular_local_equations (d q e j) v f (𝟙 _) hCart.w
    hIdeal (actualNormalizedComponentConductor_effectiveCartier q e j hNodal hDim)
    (actualProjectiveLineTwoEndpointIdeal_effectiveCartier K v hD)
  have hGround : f ≫ r q e j = lineStructureMorphism K := by
    change E.inv ≫ r q e j = _
    rw [← hE, E.inv_hom_id_assoc]
  let G := lineFrames (K := K)
  let η := actualCanonicalModuleAtlasLine_openImmersionIso f hGround F G
  let φ := WP.Geometry.ModuleHomSheaf.Pullback.comparison f
    (actualNormalizedComponentConductorIdealModule q e j) M
  let _ : IsIso φ := actualNormalizedComponentConductorTwist_homComparison_isIso q e j hNodal
    hDim f M
  let trivial : (Scheme.Modules.pullback f).obj L ≅ unit (P (K := K)) :=
    asIso φ ≪≫ homIso (P (K := K)) (asIso α) η ≪≫
      actualProjectiveLineTwoEndpointLogarithmicUnitIso K v hD G
  exact ((Scheme.Modules.pullbackId (N e j)).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr E.hom_inv_id).symm.app L ≪≫
    (Scheme.Modules.pullbackComp E.hom E.inv).symm.app L ≪≫
    (Scheme.Modules.pullback E.hom).mapIso trivial ≪≫ unitPullbackIso E.hom

end WP.AlgebraicGeometry.MarkedCurves
