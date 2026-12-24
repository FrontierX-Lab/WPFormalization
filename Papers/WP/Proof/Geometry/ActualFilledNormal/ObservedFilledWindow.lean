import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWholeCapOverlap
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowInverse
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowArea
import Papers.WP.Proof.Geometry.ActualFilledNormal.OpenWindowMeasure
import Papers.WP.Proof.Geometry.ActualFilledNormal.StockAreaTransport
import Papers.WP.Proof.Geometry.ActualCuspDisk.OldWindowBuffer

/-! Glue the literal old map and all matched stock disks for the observed
window. The output is on the two original filled carriers with their
actual area and tensors and contains both required path buffers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.PlanarCutoffs WP.V5.Task2.CriticalMoving

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance observedFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance observedFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance observedSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance observedSecondFree : IsCancelSMul D.lift.group ℍ := D.free
local instance observedFirstMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance observedFirstBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance observedSecondMeasurable : MeasurableSpace (FilledPoint D.lift.group) := borel _
local instance observedSecondBorel : BorelSpace (FilledPoint D.lift.group) := ⟨rfl⟩

private theorem closed_physical_cap_subset_stock (j : Fin C.atlas.count) :
    n1ClosedFilledCuspDisk C j ⊆ (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
  rw [n1ClosedFilledCuspDisk,← sourceCuspEquiv_region C j,
    ← range_closedCenterDisk_at_depth C.lift.group _ normInnerCut normInnerCut_pos normInnerCut_lt_fillCut,
    centerFilledChart_source]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,rfl⟩

private theorem stock_chart_sources_disjoint (j j' : Fin C.atlas.count) (hj : j ≠ j') :
    Disjoint (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source
      (centerFilledChart C.lift.group (sourceCuspEquiv C j')).source := by
  rw [centerFilledChart_source,centerFilledChart_source]
  exact centerChart_ranges_disjoint C.lift.group _ _ ((sourceCuspEquiv C).injective.ne hj)

/-- A single physical observed old isometry determines one jointly
compatible atlas on both enlarged actual filled windows. The true filled
area and the exact real tangent tensors are transported. -/
theorem actual_observed_old_window_glues_filling {o p : ℍ} {r W τ η : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (hOldArea : (actualOldClosedBallArea C o r).map F = actualOldClosedBallArea D p r)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hp : OrbitSurface.projection D.lift.group p ∈ rootDepthCore D τ)
    (hη : 0 ≤ η) (hDeep : τ+W ≤ η)
    (hOuter : Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut) ≤ η)
    (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r) :
    ∃ e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group),
      e (oldPoint C.lift.group (OrbitSurface.projection C.lift.group o)) =
        oldPoint D.lift.group (OrbitSurface.projection D.lift.group p) ∧
      oldWindowFilledCarrier C (OrbitSurface.projection C.lift.group o) W ⊆ e.source ∧
      oldWindowFilledCarrier D (OrbitSurface.projection D.lift.group p) W ⊆ e.target ∧
      FilledTensorPullback C D e ∧ FilledTensorPullback D C e.symm ∧
      ((filledModifiedMeasure C).restrict e.source).map e = (filledModifiedMeasure D).restrict e.target := by
  classical
  let hW' : W ≤ r := by linarith
  let E := actualOldOpenWindowMap C D hr.le hPos hW' F hF
  obtain ⟨labels,hLabels⟩ := observed_visible_cap_pairing_with_levels C D hr F hF ho hp hη hDeckBudget hSeamBudget
  let L (j : VisibleCuspLabel C o W) := (hLabels j).choose
  let cap (j : VisibleCuspLabel C o W) := actualStockCuspMap C D j.val (labels j).val (L j)
  have hSource (j : VisibleCuspLabel C o W) :
      (cap j).source = (centerFilledChart C.lift.group (sourceCuspEquiv C j.val)).source :=
    actualStockCuspMap_source C D j.val (labels j).val (L j)
  have hTarget (j : VisibleCuspLabel C o W) :
      (cap j).target = (centerFilledChart D.lift.group (sourceCuspEquiv D (labels j).val)).source :=
    actualStockCuspMap_target C D j.val (labels j).val (L j)
  have hOldSrc : E.source = oldPoint C.lift.group '' ball (OrbitSurface.projection C.lift.group o) W :=
    actualOldOpenWindowMap_source C D hr.le hPos hW' F hF
  have hOldTar : E.target = oldPoint D.lift.group '' ball (OrbitSurface.projection D.lift.group p) W :=
    actualOldOpenWindowMap_target C D hr.le hPos hW' F hF
  have hCapOld (j : VisibleCuspLabel C o W) : EqOn (cap j) E ((cap j).source ∩ E.source) := by
    obtain ⟨hImage,_,hBand⟩ := (hLabels j).choose_spec
    exact observed_stock_map_agrees_on_whole_old_overlap C D hr hPos F hF ho hη hOuter
      hDeckBudget hSeamBudget j.val (labels j).val (L j) hImage hBand
  have hCapOldSymm (j : VisibleCuspLabel C o W) : EqOn (cap j).symm E.symm ((cap j).target ∩ E.target) := by
    intro y hy
    have hyOld := hy.2
    rw [hOldTar] at hyOld
    obtain ⟨q,hq,rfl⟩ := hyOld
    have hyStock := hy.1
    rw [hTarget j] at hyStock
    obtain ⟨v,θ,hQ,hv,hBandRange⟩ := old_stock_point_in_observed_height_band D p hp hDeep hOuter
      (labels j).val q hq hyStock
    obtain ⟨_,hLevels,hBand⟩ := (hLabels j).choose_spec
    have hyIm : oldPoint D.lift.group q ∈ (cap j) '' filledHeightCircle C j.val v := by
      rw [hLevels v hv]
      exact ⟨θ,congrArg (oldPoint D.lift.group) hQ⟩
    obtain ⟨_,⟨φ,rfl⟩,hMap⟩ := hyIm
    let x := oldPoint C.lift.group (heightPoint C j.val φ v)
    have hMap' : cap j x = oldPoint D.lift.group q := hMap
    obtain ⟨z,hZ,hz⟩ := hBand v.val φ hv hBandRange v.property
    let a := upstairsBallProjection C.lift.group z
    let c := ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le
    have hFRead : (F a).val = q := (oldPoint_isOpenEmbedding D.lift.group).injective (hz.symm.trans hMap')
    have hSmall : a.val ∈ ball (OrbitSurface.projection C.lift.group o) W := by
      have hD := F.dist_eq a c
      have hF' : F c = ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le := hF
      rw [hF'] at hD
      change dist (F a).val (OrbitSurface.projection D.lift.group p) =
        dist a.val (OrbitSurface.projection C.lift.group o) at hD
      rw [hFRead] at hD
      exact mem_ball.mpr (hD ▸ (mem_ball.mp hq))
    have hxOld : x ∈ E.source := by
      rw [hOldSrc]
      have hX : heightPoint C j.val φ v ∈ ball (OrbitSurface.projection C.lift.group o) W := by
        change OrbitSurface.projection C.lift.group z.val ∈ ball (OrbitSurface.projection C.lift.group o) W at hSmall
        rw [hZ] at hSmall
        exact hSmall
      exact ⟨_,hX,rfl⟩
    have hxCap : x ∈ (cap j).source := by
      rw [hSource j]
      exact filledHeightCircle_subset_stock_chart C j.val v hv (mem_range_self φ)
    have hOld : E x = oldPoint D.lift.group q := by
      have h := actualOldOpenWindowMap_apply_point C D hr.le hPos hW' F hF a hSmall
      change E (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z.val)) = oldPoint D.lift.group (F a).val at h
      rwa [hZ,hFRead] at h
    calc
      _ = (cap j).symm (cap j x) := congrArg (cap j).symm hMap'.symm
      _ = x := (cap j).left_inv hxCap
      _ = E.symm (E x) := (E.left_inv hxOld).symm
      _ = _ := congrArg E.symm hOld
  let pieces (j : Option (VisibleCuspLabel C o W)) := j.elim E cap
  have hFor : ∀ i j, EqOn (pieces i) (pieces j) ((pieces i).source ∩ (pieces j).source) := by
    intro i j x hx
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact (hCapOld j ⟨hx.2,hx.1⟩).symm
    | some i => cases j with
      | none => exact hCapOld i hx
      | some j =>
        by_cases he : i = j
        · subst j; rfl
        · have hx₁ : x ∈ (cap i).source := hx.1
          have hx₂ : x ∈ (cap j).source := hx.2
          rw [hSource i] at hx₁
          rw [hSource j] at hx₂
          exact False.elim (Set.disjoint_left.mp (stock_chart_sources_disjoint C i.val j.val
            (fun h => he (Subtype.ext h))) hx₁ hx₂)
  have hRev : ∀ i j, EqOn (pieces i).symm (pieces j).symm ((pieces i).target ∩ (pieces j).target) := by
    intro i j x hx
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact (hCapOldSymm j ⟨hx.2,hx.1⟩).symm
    | some i => cases j with
      | none => exact hCapOldSymm i hx
      | some j =>
        by_cases he : i = j
        · subst j; rfl
        · have hx₁ : x ∈ (cap i).target := hx.1
          have hx₂ : x ∈ (cap j).target := hx.2
          rw [hTarget i] at hx₁
          rw [hTarget j] at hx₂
          exact False.elim (Set.disjoint_left.mp (stock_chart_sources_disjoint D (labels i).val (labels j).val
            (fun h => he (labels.injective (Subtype.ext h)))) hx₁ hx₂)
  let : Nonempty (FilledPoint C.lift.group) := ⟨oldPoint C.lift.group (OrbitSurface.projection C.lift.group o)⟩
  let : Nonempty (FilledPoint D.lift.group) := ⟨oldPoint D.lift.group (OrbitSurface.projection D.lift.group p)⟩
  obtain ⟨e,hS,hT,hEq,hInv⟩ := exists_openPartialHomeomorph_of_agreement pieces hFor hRev
  have hRootDom : oldPoint C.lift.group (OrbitSurface.projection C.lift.group o) ∈ E.source := by
    rw [hOldSrc]
    exact mem_image_of_mem _ (mem_ball_self hPos)
  have hRootMap : E (oldPoint C.lift.group (OrbitSurface.projection C.lift.group o)) =
      oldPoint D.lift.group (OrbitSurface.projection D.lift.group p) := by
    have h := actualOldOpenWindowMap_apply_point C D hr.le hPos hW' F hF
      (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) (mem_ball_self hPos)
    rwa [hF] at h
  refine ⟨e,(hEq none hRootDom).trans hRootMap,?_,?_,?_,?_,?_⟩
  · rw [hS]
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨none,hOldSrc.symm ▸ hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hv,hx⟩ := mem_iUnion.mp hj
      let j' : VisibleCuspLabel C o W := ⟨j,hv⟩
      refine mem_iUnion.mpr ⟨some j',?_⟩
      change x ∈ (cap j').source
      rw [hSource j']
      exact closed_physical_cap_subset_stock C j hx
  · rw [hT]
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨none,hOldTar.symm ▸ hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hv,hx⟩ := mem_iUnion.mp hj
      let j' : VisibleCuspLabel D p W := ⟨j,hv⟩
      obtain ⟨i,hi⟩ := labels.surjective j'
      refine mem_iUnion.mpr ⟨some i,?_⟩
      change x ∈ (cap i).target
      rw [hTarget i,hi]
      exact closed_physical_cap_subset_stock D j hx
  · apply filledTensorPullback_of_agreement_on_open_cover C D e pieces hS.le hEq
    rintro (_|j)
    · exact actualOldOpenWindowMap_tensor C D hr hPos hW F hF
    · exact actualStockCuspMap_tensor C D j.val (labels j).val (L j)
  · apply filledTensorPullback_of_agreement_on_open_cover D C e.symm (fun i => (pieces i).symm) hT.le hInv
    rintro (_|j)
    · exact actualOldOpenWindowMap_tensor_symm C D hr hPos hW F hF
    · exact actualStockCuspMap_tensor_symm C D j.val (labels j).val (L j)
  · apply openPartialHomeomorph_area_of_open_cover e pieces hS hT hEq hInv
    rintro (_|j)
    · exact actualOldOpenWindowMap_area C D hr hPos hW F hF hOldArea
    · exact actualStockCuspMap_area C D j.val (labels j).val (L j)

end WP.V5.Spectral.ActualFilledNormal
