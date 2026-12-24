import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassVisibleCapPairing
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassWindowBuffer
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowInverse
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowArea
import Papers.WP.Proof.Geometry.ActualFilledNormal.OpenWindowMeasure
import Papers.WP.Proof.Geometry.ActualFilledNormal.StockAreaTransport

/-! Exact physical gluing for an old measured ball between any original
finite or infinite surfaces, with the true original stocks retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Task2.CriticalMoving

variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
local instance observedClassFirstMeasurable : MeasurableSpace (FilledPoint G) := borel _
local instance observedClassFirstBorel : BorelSpace (FilledPoint G) := ⟨rfl⟩
local instance observedClassSecondMeasurable : MeasurableSpace (FilledPoint H) := borel _
local instance observedClassSecondBorel : BorelSpace (FilledPoint H) := ⟨rfl⟩

private theorem group_closed_physical_cap_subset_stock (c : ParabolicCuspClass G) :
    bufferedClosedCap G normInnerCut c ⊆ (centerFilledChart G c).source := by
  rw [groupClosedCap_eq_range G c,centerFilledChart_source]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,rfl⟩

private theorem group_stock_chart_sources_disjoint (c d : ParabolicCuspClass G) (hcd : c ≠ d) :
    Disjoint (centerFilledChart G c).source (centerFilledChart G d).source := by
  rw [centerFilledChart_source,centerFilledChart_source]
  exact centerChart_ranges_disjoint G c d hcd

/-- A single physical observed old isometry determines one jointly
compatible atlas on both enlarged actual filled windows. The true filled
area and the exact real tangent tensors are transported. -/
theorem group_observed_old_window_glues_filling {o p : ℍ} {r W τ η : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hF : F (ambientBallRoot G (OrbitSurface.projection G o) r hr.le) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr.le)
    (hOldArea : (WP.V5.Local.ambientBallArea G (OrbitSurface.projection G o) r).map F = WP.V5.Local.ambientBallArea H (OrbitSurface.projection H p) r)
    (ho : OrbitSurface.projection G o ∈ groupRootDepthCore G τ)
    (hp : OrbitSurface.projection H p ∈ groupRootDepthCore H τ)
    (hη : 0 ≤ η) (hDeep : τ+W ≤ η)
    (hOuter : Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut) ≤ η)
    (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r) :
    ∃ e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H),
      e (oldPoint G (OrbitSurface.projection G o)) =
        oldPoint H (OrbitSurface.projection H p) ∧
      retainedFilledCarrier G (ball (OrbitSurface.projection G o) W) ⊆ e.source ∧
      retainedFilledCarrier H (ball (OrbitSurface.projection H p) W) ⊆ e.target ∧
      GroupFilledTensorPullback G H e ∧ GroupFilledTensorPullback H G e.symm ∧
      ((areaMeasure (groupActualWeight G)).restrict e.source).map e = (areaMeasure (groupActualWeight H)).restrict e.target := by
  classical
  let hW' : W ≤ r := by linarith
  let E := groupOldOpenWindowMap G H hr.le hPos hW' F hF
  obtain ⟨labels,hLabels⟩ := observed_visible_class_cap_pairing G H hr F hF ho hp hη hDeckBudget hSeamBudget
  let L (j : VisibleCuspClass G o W) := (hLabels j).choose
  let cap (j : VisibleCuspClass G o W) := classStockCuspMap G H j.val (labels j).val (L j)
  have hSource (j : VisibleCuspClass G o W) :
      (cap j).source = (centerFilledChart G j.val).source :=
    classStockCuspMap_source G H j.val (labels j).val (L j)
  have hTarget (j : VisibleCuspClass G o W) :
      (cap j).target = (centerFilledChart H (labels j).val).source :=
    classStockCuspMap_target G H j.val (labels j).val (L j)
  have hOldSrc : E.source = oldPoint G '' ball (OrbitSurface.projection G o) W :=
    groupOldOpenWindowMap_source G H hr.le hPos hW' F hF
  have hOldTar : E.target = oldPoint H '' ball (OrbitSurface.projection H p) W :=
    groupOldOpenWindowMap_target G H hr.le hPos hW' F hF
  have hCapOld (j : VisibleCuspClass G o W) : EqOn (cap j) E ((cap j).source ∩ E.source) := by
    intro y hy
    have hyOld := hy.2
    rw [hOldSrc] at hyOld
    obtain ⟨q,hq,rfl⟩ := hyOld
    have hyStock := hy.1
    rw [hSource j] at hyStock
    obtain ⟨v,θ,hQ,hv,hBandRange⟩ := group_stock_point_in_old_height_band G o ho hDeep hOuter
      j.val q hq hyStock
    obtain ⟨_,_,hBand⟩ := (hLabels j).choose_spec
    obtain ⟨z,hZ,hz⟩ := hBand v.val θ hv hBandRange v.property
    let a := upstairsBallProjection G z
    have hSmall : a.val ∈ ball (OrbitSurface.projection G o) W := by
      change OrbitSurface.projection G z.val ∈ _
      rwa [hZ,hQ]
    have hOld := groupOldOpenWindowMap_apply_point G H hr.le hPos hW' F hF a hSmall
    change E (oldPoint G (OrbitSurface.projection G z.val)) = oldPoint H (F a).val at hOld
    rw [hZ,hQ] at hOld
    change (cap j) (oldPoint G
      (OrbitSurface.projection G (classUnitFrame G j.val • Cusps.upperPoint θ v))) =
        oldPoint H (F a).val at hz
    rw [hQ] at hz
    exact hz.trans hOld.symm
  have hCapOldSymm (j : VisibleCuspClass G o W) : EqOn (cap j).symm E.symm ((cap j).target ∩ E.target) := by
    intro y hy
    have hyOld := hy.2
    rw [hOldTar] at hyOld
    obtain ⟨q,hq,rfl⟩ := hyOld
    have hyStock := hy.1
    rw [hTarget j] at hyStock
    obtain ⟨v,θ,hQ,hv,hBandRange⟩ := group_stock_point_in_old_height_band H p hp hDeep hOuter
      (labels j).val q hq hyStock
    obtain ⟨_,hLevels,hBand⟩ := (hLabels j).choose_spec
    have hyIm : oldPoint H q ∈ (cap j) '' groupFilledHeightCircle G j.val v := by
      rw [hLevels v hv]
      exact ⟨θ,congrArg (oldPoint H) hQ⟩
    obtain ⟨_,⟨φ,rfl⟩,hMap⟩ := hyIm
    let x := oldPoint G (groupHeightPoint G j.val φ v)
    have hMap' : cap j x = oldPoint H q := hMap
    obtain ⟨z,hZ,hz⟩ := hBand v.val φ hv hBandRange v.property
    let a := upstairsBallProjection G z
    let c := ambientBallRoot G (OrbitSurface.projection G o) r hr.le
    have hFRead : (F a).val = q := (oldPoint_isOpenEmbedding H).injective (hz.symm.trans hMap')
    have hSmall : a.val ∈ ball (OrbitSurface.projection G o) W := by
      have hD := F.dist_eq a c
      have hF' : F c = ambientBallRoot H (OrbitSurface.projection H p) r hr.le := hF
      rw [hF'] at hD
      change dist (F a).val (OrbitSurface.projection H p) =
        dist a.val (OrbitSurface.projection G o) at hD
      rw [hFRead] at hD
      exact mem_ball.mpr (hD ▸ (mem_ball.mp hq))
    have hxOld : x ∈ E.source := by
      rw [hOldSrc]
      have hX : groupHeightPoint G j.val φ v ∈ ball (OrbitSurface.projection G o) W := by
        change OrbitSurface.projection G z.val ∈ ball (OrbitSurface.projection G o) W at hSmall
        rw [hZ] at hSmall
        exact hSmall
      exact ⟨_,hX,rfl⟩
    have hxCap : x ∈ (cap j).source := by
      rw [hSource j]
      exact groupFilledHeightCircle_subset_stock G j.val v hv (mem_range_self φ)
    have hOld : E x = oldPoint H q := by
      have h := groupOldOpenWindowMap_apply_point G H hr.le hPos hW' F hF a hSmall
      change E (oldPoint G (OrbitSurface.projection G z.val)) = oldPoint H (F a).val at h
      rwa [hZ,hFRead] at h
    calc
      _ = (cap j).symm (cap j x) := congrArg (cap j).symm hMap'.symm
      _ = x := (cap j).left_inv hxCap
      _ = E.symm (E x) := (E.left_inv hxOld).symm
      _ = _ := congrArg E.symm hOld
  let pieces (j : Option (VisibleCuspClass G o W)) := j.elim E cap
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
          exact False.elim (Set.disjoint_left.mp (group_stock_chart_sources_disjoint G i.val j.val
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
          exact False.elim (Set.disjoint_left.mp (group_stock_chart_sources_disjoint H (labels i).val (labels j).val
            (fun h => he (labels.injective (Subtype.ext h)))) hx₁ hx₂)
  let : Nonempty (FilledPoint G) := ⟨oldPoint G (OrbitSurface.projection G o)⟩
  let : Nonempty (FilledPoint H) := ⟨oldPoint H (OrbitSurface.projection H p)⟩
  obtain ⟨e,hS,hT,hEq,hInv⟩ := exists_openPartialHomeomorph_of_agreement pieces hFor hRev
  have hRootDom : oldPoint G (OrbitSurface.projection G o) ∈ E.source := by
    rw [hOldSrc]
    exact mem_image_of_mem _ (mem_ball_self hPos)
  have hRootMap : E (oldPoint G (OrbitSurface.projection G o)) =
      oldPoint H (OrbitSurface.projection H p) := by
    have h := groupOldOpenWindowMap_apply_point G H hr.le hPos hW' F hF
      (ambientBallRoot G (OrbitSurface.projection G o) r hr.le) (mem_ball_self hPos)
    rwa [hF] at h
  refine ⟨e,(hEq none hRootDom).trans hRootMap,?_,?_,?_,?_,?_⟩
  · rw [hS]
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨none,hOldSrc.symm ▸ hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hv,hx⟩ := mem_iUnion.mp hj
      have hMeet : (closure (cuspClassRegionAt G normInnerCut j) ∩
          ball (OrbitSurface.projection G o) W).Nonempty := hv
      obtain ⟨u,hu⟩ := hMeet
      let j' : VisibleCuspClass G o W := ⟨j,⟨u,hu.2,hu.1⟩⟩
      refine mem_iUnion.mpr ⟨some j',?_⟩
      change x ∈ (cap j').source
      rw [hSource j']
      exact group_closed_physical_cap_subset_stock G j hx
  · rw [hT]
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨none,hOldTar.symm ▸ hx⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hv,hx⟩ := mem_iUnion.mp hj
      have hMeet : (closure (cuspClassRegionAt H normInnerCut j) ∩
          ball (OrbitSurface.projection H p) W).Nonempty := hv
      obtain ⟨u,hu⟩ := hMeet
      let j' : VisibleCuspClass H p W := ⟨j,⟨u,hu.2,hu.1⟩⟩
      obtain ⟨i,hi⟩ := labels.surjective j'
      refine mem_iUnion.mpr ⟨some i,?_⟩
      change x ∈ (cap i).target
      rw [hTarget i,hi]
      exact group_closed_physical_cap_subset_stock H j hx
  · apply groupFilledTensorPullback_of_agreement_on_open_cover G H e pieces hS.le hEq
    rintro (_|j)
    · exact groupOldOpenWindowMap_tensor G H hr hPos hW F hF
    · exact classStockCuspMap_tensor G H j.val (labels j).val (L j)
  · apply groupFilledTensorPullback_of_agreement_on_open_cover H G e.symm (fun i => (pieces i).symm) hT.le hInv
    rintro (_|j)
    · exact groupOldOpenWindowMap_tensor_symm G H hr hPos hW F hF
    · exact classStockCuspMap_tensor_symm G H j.val (labels j).val (L j)
  · let : Finite (VisibleCuspClass G o W) := visible_cuspClass_finite G o W
    apply openPartialHomeomorph_area_of_open_cover e pieces hS hT hEq hInv
    rintro (_|j)
    · exact groupOldOpenWindowMap_area G H hr hPos hW F hF hOldArea
    · exact classStockCuspMap_area G H j.val (labels j).val (L j)

end WP.V5.Spectral.ActualFilledNormal
