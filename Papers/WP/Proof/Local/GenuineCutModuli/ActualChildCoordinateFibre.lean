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
set_option maxHeartbeats 1000000

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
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
local notation "C" c:max => ((F c).family.coordinates (L c).val (L c).nonnegative).chart.toMeasurableEquiv
local notation "μ" c:max => BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
local notation "T" => Fin r → ℝ
local notation "Z" => CutFNPositiveChildren D


/-- The actual fixed physical fibre in positive child coordinates is
the original full-orbifold product with the actual real period factor. -/
theorem lintegral_actual_child_coordinate_fibre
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
    (ψ : CutModuli (W0 := W₀) (D := D) J st → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ p : T × Z, ψ (markedParametersToCutModuli W₀ J D st
      (markedCutOfJointCoordinates W₀ J D st x p.2)) * weight p ∂volume.prod (Measure.pi fun c => ν c)) =
      (∫⁻ y : PieceTuple (G := G) D x.val, ψ ⟨x,y⟩ ∂pieceWP (G := G) D x.val) *
        ∏ i, ENNReal.ofReal (x.val i) := by
  let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
    ((F c).family.action (L c).val (L c).nonnegative).action
  let E := MeasurableEquiv.piCongrRight (fun c : Fin D.components => C c)
  let p := MeasurableEquiv.prodCongr (MeasurableEquiv.refl T) E
  let _ (c : Fin D.components) : SigmaFinite (ν c) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by rw [positiveCoordinateMeasure_map]; infer_instance)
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
  let f (y : PieceTuple (G := G) D x.val) := ψ ⟨x,y⟩
  have hf : Measurable f := by
    apply hψ.comp
    apply measurable_comap_iff.mpr
    change Measurable (fun y : PieceTuple (G := G) D x.val => (x.val,fun c : Fin D.components =>
      moduliSlice (P c) (L c) (((F c).toOriginal _ (L c).nonnegative).symm (y c))))
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro c
    exact ((measurable_moduliSlice _ _).comp ((F c).toOriginal _ _).symm.measurable).comp (measurable_pi_apply c)
  let read (z : T × Z) := ψ (markedParametersToCutModuli W₀ J D st
    (markedCutOfJointCoordinates W₀ J D st x z.2)) * weight z
  have hRead : Measurable read :=
    (hψ.comp ((measurable_markedParametersToCutModuli W₀ J D st).comp
      (measurable_markedCutOfJointCoordinates W₀ J D st (fun _ : T × Z => x) (fun c z => z.2 c)
        measurable_const (fun c => (measurable_pi_apply c).comp measurable_snd)))).mul hw
  let w := weight ∘ p
  have hw' : Measurable w := hw.comp p.measurable
  have hReadout (z : T × (∀ c, Y c)) : read (p z) =
      f (fun c => (F c).originalChildQuotient (L c).val (L c).nonnegative (z.2 c)) * w z := by
    have hPoint : markedParametersToCutModuli W₀ J D st
        (markedCutOfJointCoordinates W₀ J D st x (p z).2) =
        ⟨x,fun c => (F c).originalChildQuotient (L c).val (L c).nonnegative (z.2 c)⟩ := by
      apply congrArg (Sigma.mk x)
      funext c
      change (F c).originalChildQuotient _ _ ((C c).symm ((C c) (z.2 c))) = _
      rw [(C c).symm_apply_apply]
    change ψ (markedParametersToCutModuli W₀ J D st
      (markedCutOfJointCoordinates W₀ J D st x (p z).2)) * w z =
        ψ ⟨x,fun c => (F c).originalChildQuotient (L c).val (L c).nonnegative (z.2 c)⟩ * w z
    rw [hPoint]
  change (∫⁻ z, read z ∂volume.prod (Measure.pi fun c => ν c)) = _
  rw [←hp.lintegral_comp hRead]
  simp_rw [hReadout]
  exact lintegral_actual_child_product_with_physical_periods W₀ J D st x e shift hAct w hw' hWeight f hf

end WP.V5.GenuineChildCut
