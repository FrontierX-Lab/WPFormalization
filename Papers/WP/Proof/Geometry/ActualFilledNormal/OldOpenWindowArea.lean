import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowMap
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassOldArea

/-! The actual old measured observation transports the full original
modified area on its smaller old window, including both correction factors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric Filter MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal

section ArbitraryArea
variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
local instance groupOpenAreaFirstMeasurable : MeasurableSpace (FilledPoint G) := borel _
local instance groupOpenAreaFirstBorel : BorelSpace (FilledPoint G) := ⟨rfl⟩
local instance groupOpenAreaSecondMeasurable : MeasurableSpace (FilledPoint H) := borel _
local instance groupOpenAreaSecondBorel : BorelSpace (FilledPoint H) := ⟨rfl⟩

private theorem group_physical_old_area_from_closed_ball (o : ℍ) (r W : ℝ) (hW : W ≤ r) :
    let A := AmbientBall G (OrbitSurface.projection G o) r
    let S := ball (OrbitSurface.projection G o) W
    let v : A → OrbitSurface G := Subtype.val
    let μ := ((WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).restrict (v ⁻¹' S)).withDensity ((groupOldDensity G) ∘ v)
    μ.map (oldPoint G ∘ v) = (areaMeasure (groupActualWeight G)).restrict (oldPoint G '' S) := by
  intro A S v μ
  let area := OrbitSurface.area G
  let old := oldPoint G
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have ho : MeasurableEmbedding old := (oldPoint_isOpenEmbedding G).measurableEmbedding
  have hIncl : S ⊆ closedBall (OrbitSurface.projection G o) r :=
    fun _ hx => hx.le.trans hW
  have hBase : Measure.map v ((WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).restrict (v ⁻¹' S)) = area.restrict S := by
    rw [← hv.restrict_map,WP.V5.Local.ambientBallArea,map_comap_subtype_coe isClosed_closedBall.measurableSet,
      Measure.restrict_restrict_of_subset hIncl]
  have hMod : μ.map v = (groupModifiedOldMeasure G).restrict S := by
    change Measure.map v (((WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).restrict (v ⁻¹' S)).withDensity
      (groupOldDensity G ∘ v)) = _
    rw [map_density_comp _ v hv.measurable _ (measurable_groupOldDensity G),hBase,
      ← restrict_withDensity hS]
    rfl
  change μ.map (old ∘ v) = (areaMeasure (groupActualWeight G)).restrict (old '' S)
  rw [← Measure.map_map ho.measurable hv.measurable,hMod,group_area_eq_map_modifiedOld G,
    Measure.restrict_map ho.measurable (ho.measurableSet_image.mpr hS),ho.injective.preimage_image]

/-- On the actual smaller original old ball the original old area measure
from the observed isometry, reweighted by its true modified metric factor,
becomes the whole restricted new area of the same open old window. -/
theorem groupOldOpenWindowMap_area {o p : ℍ} {r W : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr.le) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr.le)
    (hOldArea : (WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).map F = WP.V5.Local.ambientBallArea H (OrbitSurface.projection H p) r) :
    let e := groupOldOpenWindowMap G H hr.le hPos (by linarith : W ≤ r) F hRoot
    ((areaMeasure (groupActualWeight G)).restrict e.source).map e = (areaMeasure (groupActualWeight H)).restrict e.target := by
  intro e
  let hW' : W ≤ r := by linarith
  let A := AmbientBall G (OrbitSurface.projection G o) r
  let B := AmbientBall H (OrbitSurface.projection H p) r
  let c := ambientBallRoot G (OrbitSurface.projection G o) r hr.le
  let d := ambientBallRoot H (OrbitSurface.projection H p) r hr.le
  let v : A → OrbitSurface G := Subtype.val
  let u : B → OrbitSurface H := Subtype.val
  let S := v ⁻¹' ball (OrbitSurface.projection G o) W
  let T := u ⁻¹' ball (OrbitSurface.projection H p) W
  let i : A → FilledPoint G := oldPoint G ∘ v
  let k : B → FilledPoint H := oldPoint H ∘ u
  let μ := (WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).restrict S
  let ν := (WP.V5.Local.ambientBallArea H (OrbitSurface.projection H p) r).restrict T
  let μ' := μ.withDensity (groupOldDensity G ∘ v)
  let ν' := ν.withDensity (groupOldDensity H ∘ u)
  have hS : MeasurableSet S := isOpen_ball.measurableSet.preimage measurable_subtype_coe
  have hT : MeasurableSet T := isOpen_ball.measurableSet.preimage measurable_subtype_coe
  have hFm : Measurable (F : A → B) := F.continuous.measurable
  have hi : Measurable i := (continuous_oldPoint G).measurable.comp measurable_subtype_coe
  have hk : Measurable k := (continuous_oldPoint H).measurable.comp measurable_subtype_coe
  have hST : (F : A → B) ⁻¹' T = S := by
    ext x
    change dist (F x) d < W ↔ dist x c < W
    have hcd : F c = d := hRoot
    rw [← hcd,F.dist_eq]
  have hBase : μ.map (F : A → B) = ν := by
    have h := congrArg (fun m : Measure B => m.restrict T) hOldArea
    change ((WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).map (F : A → B)).restrict T = ν at h
    rw [Measure.restrict_map hFm hT,hST] at h
    exact h
  obtain ⟨E,_,hRead,hWeight⟩ := old_rooted_ball_recovers_groupModifiedOldFactor G H hr F hRoot
  have hWgt : (groupOldDensity H ∘ u) ∘ (F : A → B) =ᵐ[μ] groupOldDensity G ∘ v := by
    filter_upwards [ae_restrict_mem (μ := WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r) hS] with x hx
    change x.val ∈ ball (OrbitSurface.projection G o) W at hx
    rw [← OrbitSurface.image_ball_projection] at hx
    obtain ⟨z,hz,hX⟩ := hx
    let z' : ball o r := ⟨z,hz.trans_le hW'⟩
    have hProj : upstairsBallProjection G z' = x := Subtype.ext hX
    have hQ := hRead z'
    change OrbitSurface.projection H (E z) = (F (upstairsBallProjection G z')).val at hQ
    rw [hProj] at hQ
    have h := hWeight z (by linarith [mem_ball.mp hz])
    rw [hX,hQ] at h
    exact congrArg ENNReal.ofReal h.symm
  have hMod : μ'.map (F : A → B) = ν' := by
    change Measure.map F (μ.withDensity (groupOldDensity G ∘ v)) = ν.withDensity (groupOldDensity H ∘ u)
    rw [← withDensity_congr_ae hWgt,map_density_comp μ F hFm _ ((measurable_groupOldDensity H).comp measurable_subtype_coe),hBase]
  have hPushC : μ'.map i = (areaMeasure (groupActualWeight G)).restrict e.source := by
    rw [groupOldOpenWindowMap_source]
    exact group_physical_old_area_from_closed_ball G o r W hW'
  have hPushD : ν'.map k = (areaMeasure (groupActualWeight H)).restrict e.target := by
    rw [groupOldOpenWindowMap_target]
    exact group_physical_old_area_from_closed_ball H p r W hW'
  have hAe : AEMeasurable e (μ'.map i) := by
    rw [hPushC]
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  have hAgree : (e : FilledPoint G → FilledPoint H) ∘ i =ᵐ[μ'] k ∘ F := by
    have hSupp : ∀ᵐ x ∂μ', x ∈ S :=
      (withDensity_absolutelyContinuous μ (groupOldDensity G ∘ v)).ae_le
        (ae_restrict_mem (μ := WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r) hS)
    filter_upwards [hSupp] with x hx
    exact groupOldOpenWindowMap_apply_point G H hr.le hPos hW' F hRoot x hx
  rw [← hPushC,AEMeasurable.map_map_of_aemeasurable hAe hi.aemeasurable,
    Measure.map_congr hAgree,← Measure.map_map hk hFm,hMod,hPushD]

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance oldAreaFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance oldAreaFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance oldAreaSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance oldAreaSecondFree : IsCancelSMul D.lift.group ℍ := D.free
local instance oldAreaFirstMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance oldAreaFirstBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance oldAreaSecondMeasurable : MeasurableSpace (FilledPoint D.lift.group) := borel _
local instance oldAreaSecondBorel : BorelSpace (FilledPoint D.lift.group) := ⟨rfl⟩

/-- Physical area on the actual original closed old ball. -/
def actualOldClosedBallArea (o : ℍ) (r : ℝ) :
    Measure (AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r) :=
  (OrbitSurface.area C.lift.group).comap Subtype.val

/-- On the actual smaller original old ball the original old area measure
from the observed isometry, reweighted by its true modified metric factor,
becomes the whole restricted new area of the same open old window. -/
theorem actualOldOpenWindowMap_area {o p : ℍ} {r W : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (hOldArea : (actualOldClosedBallArea C o r).map F = actualOldClosedBallArea D p r) :
    let e := actualOldOpenWindowMap C D hr.le hPos (by linarith : W ≤ r) F hRoot
    ((filledModifiedMeasure C).restrict e.source).map e = (filledModifiedMeasure D).restrict e.target := by
  intro e
  have h := groupOldOpenWindowMap_area C.lift.group D.lift.group hr hPos hW F hRoot hOldArea
  rw [groupActualWeight_area_eq_filledModified C,groupActualWeight_area_eq_filledModified D] at h
  exact h

end WP.V5.Spectral.ActualFilledNormal
