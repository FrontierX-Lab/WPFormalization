import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedChildProduct
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildPhysicalOrbitIntegral
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct

/-! Express the original orbit integral in the same physical child
positive coordinates that are integrated by the adapted parent chart. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.Joint

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W₀ : ClassicalWPSource B) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)

local notation "S" c:max => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "F" c:max => J.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "L" c:max => cutLengthFace D x c
local notation "P" c:max => pieceReference W₀ D st c
local notation "K" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "C" c:max =>
  ((F c).family.coordinates (L c).val (L c).nonnegative).chart.toMeasurableEquiv
local notation "μ" c:max =>
  BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
local notation "T" => Fin r → ℝ
local notation "Z" => CutFNPositiveChildren D


/-- The measured coordinates of the chosen markings of the actual pieces. -/
def jointTwistCoordinates (y : PieceTuple (G := G) D x.val) : Z :=
  fun c => (C c) (jointTwistSection W₀ J D st x y c)

theorem jointTwistCoordinates_spec :
    Measurable (jointTwistCoordinates W₀ J D st x) ∧
    ∀ y, markedParametersToCutModuli W₀ J D st
      (markedCutOfJointCoordinates W₀ J D st x (jointTwistCoordinates W₀ J D st x y)) = ⟨x,y⟩ := by
  obtain ⟨hM,hR⟩ := jointTwistSection_spec W₀ J D st x
  refine ⟨measurable_pi_iff.mpr fun c => (C c).measurable.comp
    ((measurable_pi_apply c).comp hM),fun y => ?_⟩
  apply congrArg (Sigma.mk x)
  funext c
  change (F c).originalChildQuotient _ _
    ((C c).symm ((C c) (jointTwistSection W₀ J D st x y c))) = _
  rw [(C c).symm_apply_apply]
  exact hR y c

set_option maxHeartbeats 1000000 in
-- The full dependent product carries each labelled component and its marked action.
/-- Apply the twist formula in the original positive coordinates. -/
theorem lintegral_decorated_child_coordinates
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ (T × (∀ c, Y c))]
    (e : (∀ c, K c) × (Fin r → ℤ) ≃ Γ)
    (shift : (∀ c, K c) → (∀ c, Y c) → T)
    (hAct :
      let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ h m t y, e (h,m) • (t,y) = (shift h y + physicalTwistPeriodVector x m + t,h • y))
    (weight : T × Z → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : T × (∀ c, Y c), (∑' k : Γ,
      weight ((k • p).1,fun c => (C c) ((k • p).2 c))) = 1)
    (f : T × Z → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (k : Γ) (p : T × (∀ c, Y c)),
      f ((k • p).1,fun c => (C c) ((k • p).2 c)) = f (p.1,fun c => (C c) (p.2 c))) :
    (∫⁻ p, f p * weight p ∂volume.prod (Measure.pi fun c => ν c)) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
        f (t,jointTwistCoordinates W₀ J D st x y) ∂pieceWP (G := G) D x.val := by
  let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
    ((F c).family.action (L c).val (L c).nonnegative).action
  let E := MeasurableEquiv.piCongrRight (fun c : Fin D.components => C c)
  let p := MeasurableEquiv.prodCongr (MeasurableEquiv.refl T) E
  let _ (c : Fin D.components) : SigmaFinite (ν c) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
      (by rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ (c : Fin D.components) : SigmaFinite (μ c) := (C c).symm.measurableEmbedding.sigmaFinite_map
  have hC (c : Fin D.components) : MeasurePreserving (C c) (μ c) (ν c) := by
    refine ⟨(C c).measurable,?_⟩
    change ((ν c).map (C c).symm).map (C c) = _
    rw [Measure.map_map (C c).measurable (C c).symm.measurable,
      show (C c : Y c → _) ∘ (C c).symm = id from funext (C c).apply_symm_apply,Measure.map_id]
  have hE : MeasurePreserving E (Measure.pi fun c => μ c) (Measure.pi fun c => ν c) :=
    measurePreserving_pi (fun c => μ c) (fun c => ν c) hC
  have hp : MeasurePreserving p (volume.prod (Measure.pi fun c => μ c))
      (volume.prod (Measure.pi fun c => ν c)) := by
    refine ⟨p.measurable,?_⟩
    change (volume.prod (Measure.pi fun c => μ c)).map (Prod.map id E) = _
    rw [←Measure.map_prod_map _ _ measurable_id E.measurable,Measure.map_id,hE.map_eq]
  have hfw : Measurable (fun z => f z * weight z) := hf.mul hw
  rw [←hp.lintegral_comp hfw]
  exact lintegral_decorated_child_product W₀ J D st x e shift hAct (weight ∘ p)
    (hw.comp p.measurable) hWeight (f ∘ p) (hf.comp p.measurable) hi

end WP.V5.GenuineChildCut
