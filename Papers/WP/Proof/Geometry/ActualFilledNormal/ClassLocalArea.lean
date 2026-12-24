import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassProperMetric
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.CenterParameter
import Mathlib.MeasureTheory.Measure.Support

/-! Literal locally finite Riemannian area on the actual infinite filled
source. Chart-cell multiplicity cancels by the proved tensor cocycle and
the real Jacobian of the actual complex coordinate transitions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local instance : MeasurableSpace (FilledPoint Γ) := borel _
local instance : BorelSpace (FilledPoint Γ) := ⟨rfl⟩
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

private theorem chart_target_inter_preimage_measurable
    (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ) {S : Set (FilledPoint Γ)} (hS : MeasurableSet S) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' S) := by
  classical
  let f := e.target.piecewise (e.symm : ℂ → FilledPoint Γ) (fun _ => e.symm 0)
  have hf : Measurable f :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have hEq : e.target ∩ f ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
    ext z
    constructor <;> rintro ⟨hz, h⟩
    · exact ⟨hz,by simpa only [f,mem_preimage,piecewise_eq_of_mem _ _ _ hz] using h⟩
    · exact ⟨hz,by simpa only [f,mem_preimage,piecewise_eq_of_mem _ _ _ hz] using h⟩
  rw [← hEq]
  exact e.open_target.measurableSet.inter (hS.preimage hf)

private theorem chart_image_measurable (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ)
    {S : Set (FilledPoint Γ)} (hS : MeasurableSet S) (hSub : S ⊆ e.source) :
    MeasurableSet (e '' S) := by
  have hEq : e '' S = e.target ∩ e.symm ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.map_source (hSub hp), by rw [mem_preimage,e.left_inv (hSub hp)]; exact hp⟩
    · rintro ⟨hz,hzS⟩
      exact ⟨e.symm z,hzS,e.right_inv hz⟩
  rw [hEq]
  exact chart_target_inter_preimage_measurable Γ e hS

/-- Exact area in every genuine preferred chart on the infinite original
surface, independent of the chart chosen by the countable partition. -/
theorem group_area_apply_chart (p : FilledPoint Γ) {S : Set (FilledPoint Γ)}
    (hS : MeasurableSet S) (hSub : S ⊆ (chartAt ℂ p).source) :
    areaMeasure W S =
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupPointCoefficient Γ p z)))
        ((chartAt ℂ p) '' S) := by
  classical
  let e := chartAt ℂ p
  let μ := (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupPointCoefficient Γ p z))
  let V := fun i : ℕ => e '' (S ∩ chartCell A i)
  have hV (i : ℕ) : MeasurableSet (V i) :=
    chart_image_measurable Γ e (hS.inter (chartCell_measurable A i))
      (fun _ hx => hSub hx.1)
  have hDis : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hzx⟩ ⟨y,hy,hzy⟩
    have hxy := e.injOn (hSub hx.1) (hSub hy.1) (hzx.trans hzy.symm)
    exact Set.disjoint_left.mp (chartCell_pairwiseDisjoint A hij) hx.2 (hxy.symm ▸ hy.2)
  have hUnion : e '' S = ⋃ i, V i := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr ⟨chartIndex A x,x,⟨hx,point_mem_first_cell A x⟩,rfl⟩
    · intro hz
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
      exact ⟨x,hx.1,rfl⟩
  change areaMeasure W S = μ (e '' S)
  rw [areaMeasure_apply W S hS,hUnion,measure_iUnion hDis hV]
  apply tsum_congr
  intro i
  obtain ⟨r,hChart,hWeight⟩ := groupActualAtlas_chart_weight Γ i
  let f := (groupActualAtlas Γ).chart i
  let g := f.symm.trans e
  let T := coordinateCell A i ∩ f.symm ⁻¹' S
  have hT : MeasurableSet T := by
    have hh : coordinateCell A i ⊆ f.target := coordinateCell_subset A i
    have heq : T = coordinateCell A i ∩ (f.target ∩ f.symm ⁻¹' S) := by
      ext z
      exact ⟨fun h => ⟨h.1,hh h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [heq]
    exact (coordinateCell_measurable A i).inter (chart_target_inter_preimage_measurable Γ f hS)
  have hInside : T ⊆ g.source := fun _ hz => ⟨coordinateCell_subset A i hz.1,hSub hz.2⟩
  have hImage : g '' T = V i := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      let x := f.symm y
      have hyT : y ∈ f.target := coordinateCell_subset A i hy.1
      have hx : x ∈ f.source := f.map_target hyT
      have hxC : x ∈ chartCell A i := (coordinateCell_at A i x hx).mp
        (by change f (f.symm y) ∈ _; rw [f.right_inv hyT]; exact hy.1)
      exact ⟨x,⟨hy.2,hxC⟩,rfl⟩
    · rintro ⟨x,⟨hxS,hxC⟩,rfl⟩
      have hx : x ∈ f.source := hxC.1
      refine ⟨f x,⟨(coordinateCell_at A i x hx).mpr hxC,?_⟩,?_⟩
      · change f.symm (f x) ∈ S
        rwa [f.left_inv hx]
      · change e (f.symm (f x)) = e x
        rw [f.left_inv hx]
  let D : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hD (z : ℂ) (hz : z ∈ T) : HasFDerivWithinAt g (D z) T z := by
    have hd := (filled_transition Γ f e ((groupActualAtlas Γ).mem_atlas i) (chart_mem_atlas ℂ p)).differentiableOn (by simp)
    have hG := (hd z (hInside hz)).differentiableAt (g.open_source.mem_nhds (hInside hz))
    exact (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hDet (z : ℂ) : (D z).det = ‖deriv g z‖^2 := by
    simp [D,ContinuousLinearMap.det,LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]
  have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hD
    (g.injOn.mono hInside) (fun z => ENNReal.ofReal (groupPointCoefficient Γ p z))
  rw [hImage] at hJ
  have hTargetMeas : MeasurableSet (coordinateCell A i ∩ f.symm ⁻¹' S) := hT
  change ((coordinateArea W i).restrict (coordinateCell A i)) (f.symm ⁻¹' S) = μ (V i)
  rw [Measure.restrict_apply' (coordinateCell_measurable A i),coordinateArea,
    inter_comm (f.symm ⁻¹' S) (coordinateCell A i),
    withDensity_apply _ hTargetMeas]
  change (∫⁻ z in T, ENNReal.ofReal ((groupActualWeight Γ).weight i z)) = _
  rw [show μ (V i) = ∫⁻ z in V i, ENNReal.ofReal (groupPointCoefficient Γ p z) from
    withDensity_apply _ (hV i),hJ]
  apply setLIntegral_congr_fun hT
  intro z hz
  change ENNReal.ofReal ((groupActualWeight Γ).weight i z) =
    ENNReal.ofReal |(D z).det| * ENNReal.ofReal (groupPointCoefficient Γ p (g z))
  rw [hDet,abs_of_nonneg (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),mul_comm,hWeight]
  have hg : g = (chartAt ℂ r).symm.trans (chartAt ℂ p) := by
    change f.symm.trans e = _
    rw [show f = chartAt ℂ r from hChart]
  have hG := hInside hz
  rw [hg] at hG ⊢
  exact congrArg ENNReal.ofReal (groupPointCoefficient_transition Γ r p z hG)

/-- The inverse original preferred chart pushes its literal coordinate area
to the genuine filled area restricted to the chart source. -/
theorem group_area_chart_map (p : FilledPoint Γ) :
    let e := chartAt ℂ p
    let μ := (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupPointCoefficient Γ p z))
    (μ.restrict e.target).map e.symm = (areaMeasure W).restrict e.source := by
  intro e μ
  have hMap : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply_of_aemeasurable hMap hS,
    Measure.restrict_apply' e.open_target.measurableSet,Measure.restrict_apply hS,
    group_area_apply_chart Γ p (hS.inter e.open_source.measurableSet) inter_subset_right]
  change μ (e.symm ⁻¹' S ∩ e.target) = μ (e '' (S ∩ e.source))
  congr 1
  ext z
  constructor
  · rintro ⟨hz,hzT⟩
    exact ⟨e.symm z,⟨hz,e.map_target hzT⟩,e.right_inv hzT⟩
  · rintro ⟨x,⟨hx,hxS⟩,rfl⟩
    exact ⟨by rw [mem_preimage,e.left_inv hxS]; exact hx,e.map_source hxS⟩

/-- The derived area is locally finite on the genuine filled metric
carrier, including the new points of the infinite original surface. -/
theorem group_areaMeasure_locallyFinite : IsLocallyFiniteMeasure (areaMeasure W) := by
  constructor
  intro p
  let e := chartAt ℂ p
  let u := e p
  let F := groupPointCoefficient Γ p
  have hp := mem_chart_source ℂ p
  have hu : u ∈ e.target := e.map_source hp
  have hC : ContinuousAt F u :=
    ((groupPointCoefficient_smoothOn Γ p).contDiffAt (e.open_target.mem_nhds hu)).continuousAt
  have hT : ∀ᶠ z in 𝓝 u, z ∈ e.target := e.open_target.mem_nhds hu
  have hM : ∀ᶠ z in 𝓝 u, F z < F u+1 :=
    hC.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨r,hr,hAll⟩ := Metric.mem_nhds_iff.mp (hT.and hM)
  let U := e.symm '' ball u r
  have hSub : U ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hAll hz).1
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball (fun z hz => (hAll hz).1)
  have hPU : p ∈ U := ⟨u,mem_ball_self hr,e.left_inv hp⟩
  refine ⟨U,hU.mem_nhds hPU,?_⟩
  rw [group_area_apply_chart Γ p hU.measurableSet hSub]
  have hImage : e '' U = ball u r := by
    ext z
    constructor
    · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
      rw [e.right_inv (hAll hy).1]
      exact hy
    · intro hz
      exact ⟨e.symm z,⟨z,hz,rfl⟩,e.right_inv (hAll hz).1⟩
  rw [hImage,withDensity_apply _ measurableSet_ball]
  have hI : (∫⁻ z in ball u r, ENNReal.ofReal (F z)) ≤
      ∫⁻ _ in ball u r, ENNReal.ofReal (F u+1) :=
    setLIntegral_mono' measurableSet_ball (fun z hz => ENNReal.ofReal_le_ofReal (hAll hz).2.le)
  apply hI.trans_lt
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top (μ := volume))

/-- Every open set in the original filled topology has positive physical
area when it contains a point, including a newly filled center. -/
theorem group_areaMeasure_isOpenPos : (areaMeasure W).IsOpenPosMeasure := by
  constructor
  intro S hS hne hZero
  obtain ⟨p,hpS⟩ := hne
  let e := chartAt ℂ p
  let u := e p
  let F := groupPointCoefficient Γ p
  have hp := mem_chart_source ℂ p
  have hu : u ∈ e.target := e.map_source hp
  have hPos : 0 < F u := groupPointCoefficient_positive Γ p u hu
  have hC : ContinuousAt F u :=
    ((groupPointCoefficient_smoothOn Γ p).contDiffAt (e.open_target.mem_nhds hu)).continuousAt
  have hV : ∀ᶠ z in 𝓝 u, z ∈ e.target ∧ e.symm z ∈ S := by
    have hE : ContinuousAt e.symm u :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hu)
    have hU : e.symm u ∈ S := by
      change e.symm (e p) ∈ S
      rwa [e.left_inv hp]
    have hTarget : ∀ᶠ z in 𝓝 u, z ∈ e.target := e.open_target.mem_nhds hu
    exact hTarget.and (hE (hS.mem_nhds hU))
  have hL : ∀ᶠ z in 𝓝 u, F u / 2 < F z :=
    hC.eventually (lt_mem_nhds (half_lt_self hPos))
  obtain ⟨r,hr,hAll⟩ := Metric.mem_nhds_iff.mp (hV.and hL)
  let U := e.symm '' ball u r
  have hSub : U ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hAll hz).1.1
  have hU : IsOpen U :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (fun z hz => (hAll hz).1.1)
  have hUS : U ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hAll hz).1.2
  have hArea : areaMeasure W U = 0 := le_antisymm
    ((measure_mono hUS).trans_eq hZero) bot_le
  rw [group_area_apply_chart Γ p hU.measurableSet hSub] at hArea
  have hImage : e '' U = ball u r := by
    ext z
    constructor
    · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
      rwa [e.right_inv (hAll hy).1.1]
    · intro hz
      exact ⟨e.symm z,⟨z,hz,rfl⟩,e.right_inv (hAll hz).1.1⟩
  rw [hImage,withDensity_apply _ measurableSet_ball] at hArea
  have hI : (∫⁻ _ in ball u r, ENNReal.ofReal (F u/2)) ≤
      ∫⁻ z in ball u r, ENNReal.ofReal (F z) :=
    setLIntegral_mono' measurableSet_ball (fun z hz => ENNReal.ofReal_le_ofReal (hAll hz).2.le)
  rw [hArea,lintegral_const,Measure.restrict_apply_univ] at hI
  exact (not_lt_of_ge hI) (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hPos)).ne'
    (measure_ball_pos (volume : Measure ℂ) u hr).ne')

/-- The actual derived area has full support on the completed surface. -/
theorem group_areaMeasure_support : (areaMeasure W).support = univ := by
  let := group_areaMeasure_isOpenPos Γ
  exact Measure.support_eq_univ

end WP.V5.Spectral.ActualFilledNormal
