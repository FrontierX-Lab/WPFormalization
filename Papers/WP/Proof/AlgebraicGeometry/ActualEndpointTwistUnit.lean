import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedAtMostTwoProjectiveLine
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineTwoEndpointLogarithmicUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-! Endpoint trivialization on a curve equipped with an actual
projective-line coordinate and a reduced Cartier endpoint pair. -/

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
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ModuleHomSheaf.LineFrame
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

private abbrev P := projectiveLine K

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

variable {X Z : Scheme.{0}} (d : Z ⟶ X) [IsClosedImmersion d]

/-- Local principal regular equations of the reduced endpoint pair. -/
def ActualEndpointRegular : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (t : Γ(X, U.val)),
    x ∈ U.val ∧ d.ker.ideal U = Ideal.span {t} ∧ t ∈ nonZeroDivisorsRight Γ(X, U.val)

theorem ActualEndpointRegular.frames (h : ActualEndpointRegular d) (x : X) :
    ∃ (U : X.affineOpens), x ∈ U.val ∧ Nonempty
      ((ideal d).over U.val ≅ SheafOfModules.unit (X.ringCatSheaf.over U.val)) := by
  obtain ⟨U, a, hx, ha, hReg⟩ := h x
  obtain ⟨E⟩ := closedImmersionIdeal_frame_from_regularGenerator d U a ha hReg
  let F := Scheme.Modules.overFunctorEquiv U.val
  refine ⟨U, hx, ⟨?_⟩⟩
  change (ideal d).over U.val ≅ (unit X).over U.val
  exact (Scheme.Modules.overEquiv U.val).fullyFaithfulFunctor.preimageIso
    (F.app (ideal d) ≪≫ E ≪≫ (Scheme.Modules.restrictUnitIso U.val.ι).symm ≪≫
      (F.app (unit X)).symm)

private theorem compared (h : ActualEndpointRegular d) {Y : Scheme.{0}} (f : Y ⟶ X)
    (M : X.Modules) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f (ideal d) M) := by
  classical
  choose U hx a using h.frames d
  let W : X → X.Opens := fun x ↦ (U x).val
  have hCover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact comparison_isIso_of_unit_frames X (ideal d) M f W hCover (fun x => (a x).some)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2500000 in
-- Compare the actual Cartier ideals and canonical frames over the chosen coordinate.
/-- The canonical twist by an actual reduced endpoint pair is trivial. -/
def actualEndpointTwistUnitIso [IsReduced Z] [X.IsSeparated]
    (hd : ActualEndpointRegular d)
    (r : X ⟶ Spec (CommRingCat.of K))
    (E : X ≅ projectiveLine K) (hE : E.hom ≫ lineStructureMorphism K = r)
    (hD : Set.range (d ≫ E.hom) =
      Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K))
    (F : ∀ y : X, ActualRelativeCanonicalModuleFrame r y) :
    homSheaf X (ideal d) (actualCanonicalModuleAtlasLine F) ≅ unit X := by
  letI := lineSeparated (K := K)
  let f := E.inv
  let v := d ≫ E.hom
  let M := actualCanonicalModuleAtlasLine F
  let L := homSheaf X (ideal d) M
  let _ : IsClosedImmersion v := inferInstanceAs (IsClosedImmersion (d ≫ E.hom))
  have hCart : IsPullback v (𝟙 _) f d := by
    apply IsPullback.of_vert_isIso
    constructor
    change (d ≫ E.hom) ≫ E.inv = 𝟙 _ ≫ d
    simp only [Category.assoc, E.hom_inv_id, Category.comp_id, Category.id_comp]
  have hIdeal : v.ker = d.ker.comap f := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← hCart.isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso]
  let α := beta d v f (𝟙 _) hCart.w
  let _ : IsIso α := cartierBeta_isIso_of_regular_local_equations d v f (𝟙 _) hCart.w
    hIdeal hd (actualProjectiveLineTwoEndpointIdeal_effectiveCartier K v hD)
  have hGround : f ≫ r = lineStructureMorphism K := by
    change E.inv ≫ r = _
    rw [← hE, E.inv_hom_id_assoc]
  let G := lineFrames (K := K)
  let η := actualCanonicalModuleAtlasLine_openImmersionIso f hGround F G
  let φ := WP.Geometry.ModuleHomSheaf.Pullback.comparison f (ideal d) M
  let _ : IsIso φ := compared d hd f M
  let trivial : (Scheme.Modules.pullback f).obj L ≅ unit (P (K := K)) :=
    asIso φ ≪≫ homIso (P (K := K)) (asIso α) η ≪≫
      actualProjectiveLineTwoEndpointLogarithmicUnitIso K v hD G
  exact ((Scheme.Modules.pullbackId X).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr E.hom_inv_id).symm.app L ≪≫
    (Scheme.Modules.pullbackComp E.hom E.inv).symm.app L ≪≫
    (Scheme.Modules.pullback E.hom).mapIso trivial ≪≫ unitPullbackIso E.hom

end WP.AlgebraicGeometry.MarkedCurves
