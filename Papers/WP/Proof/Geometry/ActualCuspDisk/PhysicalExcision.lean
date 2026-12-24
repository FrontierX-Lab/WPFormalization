import Papers.WP.Proof.Geometry.ActualCuspDisk.FiniteExcisions
import Papers.WP.Proof.Geometry.ActualCuspDisk.AmbientBoundaryArc
import Papers.WP.Proof.Geometry.ActualCuspDisk.OldHorocycleChord
import Papers.WP.Proof.Geometry.ActualCuspCutoff.ClosedCuspPackingData
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.CompactBufferedCaps

/-! Finite physical cusp excisions for the old-distance comparison
in N.2. The old-metric domination of the exterior pieces is separate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.PlanarCutoffs WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem cap_lt_stock : capRadius < fillRadius :=
  cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut

section

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The actual open filled disk, at the original physical cap horocycle. -/
def groupFilledCapInterior (c : ParabolicCuspClass G) : Set (FilledPoint G) :=
  centerChart G c '' {z : FillDisk | ‖z.val‖ < capRadius}

theorem isOpen_groupFilledCapInterior (c : ParabolicCuspClass G) :
    IsOpen (groupFilledCapInterior G c) :=
  centerChart_isOpenMap G c _ (isOpen_lt continuous_subtype_val.norm continuous_const)

theorem oldPoint_mem_groupFilledCapInterior (c : ParabolicCuspClass G) (x : OrbitSurface G) :
    oldPoint G x ∈ groupFilledCapInterior G c ↔ x ∈ cuspClassRegionAt G normInnerCut c := by
  rw [← range_classDiskMap G normInnerCut normInnerCut_pos c]
  constructor
  · rintro ⟨z,hz,hEq⟩
    have hz0 : z.val ≠ 0 := by
      intro h0
      have h := hEq
      simp only [centerChart,h0,↓reduceDIte] at h
      cases h
    let w : PuncturedDisk capRadius := ⟨z.val,hz0,hz⟩
    refine ⟨w,?_⟩
    apply Sum.inl_injective
    change oldPoint G (classDiskMap G normInnerCut normInnerCut_pos c w) = _
    have hP : centerChart G c z = oldPoint G
        (classDiskMap G fillCut fillCut_pos c ⟨z.val,hz0,z.property⟩) := by
      change centerChart G c (punctureInclusion
        (⟨z.val,hz0,z.property⟩ : PuncturedDisk fillRadius)) = _
      exact centerChart_puncture G c _
    rw [hP] at hEq
    rw [classDiskMap_depth_compatible G normInnerCut fillCut normInnerCut_pos
      fillCut_pos c z.val w.property ⟨hz0,z.property⟩]
    exact hEq
  · rintro ⟨w,rfl⟩
    let z : FillDisk := ⟨w.val,w.property.2.trans cap_lt_stock⟩
    refine ⟨z,w.property.2,?_⟩
    change centerChart G c (punctureInclusion
      (⟨w.val,w.property.1,z.property⟩ : PuncturedDisk fillRadius)) = _
    rw [centerChart_puncture]
    exact congrArg (oldPoint G) (classDiskMap_depth_compatible G
      fillCut normInnerCut fillCut_pos normInnerCut_pos c w.val
      ⟨w.property.1,z.property⟩ w.property)


theorem groupClosedCap_eq_range (c : ParabolicCuspClass G) :
    bufferedClosedCap G normInnerCut c =
      Set.range (closedCenterDisk G c capRadius cap_lt_stock) :=
  (range_closedCenterDisk_at_depth G c normInnerCut normInnerCut_pos normInnerCut_lt_fillCut).symm

theorem groupInterior_subset_closedCap (c : ParabolicCuspClass G) :
    groupFilledCapInterior G c ⊆ bufferedClosedCap G normInnerCut c := by
  rw [groupClosedCap_eq_range G c]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z.val,hz.le⟩,rfl⟩

theorem groupClosedCaps_disjoint {c d : ParabolicCuspClass G} (hcd : c ≠ d) :
    Disjoint (bufferedClosedCap G normInnerCut c) (bufferedClosedCap G normInnerCut d) := by
  apply (centerChart_ranges_disjoint G c d hcd).mono
  all_goals
    rw [groupClosedCap_eq_range]
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z.val,z.property.trans_lt cap_lt_stock⟩,rfl⟩

/-- The old endpoint of an actual closed cap at its original neck. -/
theorem old_projection_of_group_cap_frontier (c : ParabolicCuspClass G)
    {x : FilledPoint G}
    (hx : x ∈ bufferedClosedCap G normInnerCut c) (hn : x ∉ groupFilledCapInterior G c) :
    let p := newPoint G c
    ∃ (w : ℂ) (hw : w ≠ 0 ∧ ‖w‖ < fillRadius),
      x ∈ (chartAt ℂ p).source ∧ chartAt ℂ p x = w ∧ ‖w‖ = capRadius ∧
        (oldInclusionPartial G).symm x = classDiskMap G fillCut fillCut_pos c ⟨w,hw⟩ := by
  intro p
  rw [groupClosedCap_eq_range G c] at hx
  obtain ⟨v, rfl⟩ := hx
  let z : FillDisk := ⟨v.val,v.property.trans_lt cap_lt_stock⟩
  have hEq : ‖v.val‖ = capRadius := le_antisymm v.property
    (le_of_not_gt (fun h => hn ⟨z,h,rfl⟩))
  have hz0 : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hEq]; exact capRadius_positive.ne')
  have hv : v.val ≠ 0 ∧ ‖v.val‖ < fillRadius := ⟨hz0,z.property⟩
  refine ⟨v.val,hv,?_,?_,hEq,?_⟩
  · change centerChart G c z ∈ (centerFilledChart G c).source
    rw [centerFilledChart_source]
    exact mem_range_self z
  · exact centerFilledChart_on_disk G c z
  · change (oldInclusionPartial G).symm
      (centerChart G c (punctureInclusion (⟨v.val,hv⟩ : PuncturedDisk fillRadius))) = _
    rw [centerChart_puncture, oldPartial_symm_oldPoint]

end

/-- The original finite-source label selects the same actual open cap. -/
def filledCapInteriorSet (j : Fin C.atlas.count) : Set (FilledPoint C.lift.group) :=
  groupFilledCapInterior C.lift.group (sourceCuspEquiv C j)

theorem isOpen_filledCapInteriorSet (j : Fin C.atlas.count) : IsOpen (filledCapInteriorSet C j) :=
  isOpen_groupFilledCapInterior C.lift.group _

theorem oldPoint_mem_filledCapInterior_iff (j : Fin C.atlas.count) (x : OrbitSurface C.lift.group) :
    oldPoint C.lift.group x ∈ filledCapInteriorSet C j ↔
      x ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j) := by
  rw [← sourceCuspEquiv_region C j]
  exact oldPoint_mem_groupFilledCapInterior C.lift.group _ x

private theorem closed_cap_eq_range (j : Fin C.atlas.count) :
    n1ClosedFilledCuspDisk C j =
      Set.range (closedCenterDisk C.lift.group (sourceCuspEquiv C j) capRadius cap_lt_stock) := by
  unfold n1ClosedFilledCuspDisk
  rw [← sourceCuspEquiv_region C j,
    range_closedCenterDisk_at_depth C.lift.group _ normInnerCut normInnerCut_pos normInnerCut_lt_fillCut]

theorem interior_cap_subset_closed (j : Fin C.atlas.count) :
    filledCapInteriorSet C j ⊆ n1ClosedFilledCuspDisk C j := by
  rw [closed_cap_eq_range C j]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z.val,hz.le⟩,rfl⟩

private theorem isClosed_closedCap (j : Fin C.atlas.count) :
    IsClosed (n1ClosedFilledCuspDisk C j) := by
  rw [closed_cap_eq_range C j]
  exact (isCompact_closedCenterDisk_range C.lift.group _ _ cap_lt_stock).isClosed

private theorem old_projection_of_actual_cap_frontier (j : Fin C.atlas.count)
    {x : FilledPoint C.lift.group}
    (hx : x ∈ n1ClosedFilledCuspDisk C j) (hn : x ∉ filledCapInteriorSet C j) :
    let c := sourceCuspEquiv C j
    let p := newPoint C.lift.group c
    ∃ (w : ℂ) (hw : w ≠ 0 ∧ ‖w‖ < fillRadius),
      x ∈ (chartAt ℂ p).source ∧ chartAt ℂ p x = w ∧ ‖w‖ = capRadius ∧
        (oldInclusionPartial C.lift.group).symm x = classDiskMap C.lift.group fillCut fillCut_pos c ⟨w,hw⟩ := by
  have hEq : n1ClosedFilledCuspDisk C j = bufferedClosedCap C.lift.group normInnerCut (sourceCuspEquiv C j) := by
    rw [closed_cap_eq_range C j,groupClosedCap_eq_range]
  rw [hEq] at hx
  exact old_projection_of_group_cap_frontier C.lift.group (sourceCuspEquiv C j) hx hn

private theorem curve_timeMeasure_ioc (γ : ℝ → FilledPoint C.lift.group) (a b : ℝ) :
    (volume.withDensity (fun r => ENNReal.ofReal (curveSpeed (actualWeight C) γ r))) (Ioc a b) =
      curveSegmentLength (actualWeight C) γ a b := by
  rw [withDensity_apply _ measurableSet_Ioc]
  unfold curveSegmentLength
  have hRes : (volume : Measure ℝ).restrict (Ioc a b) = volume.restrict (Icc a b) := by
    apply Measure.restrict_congr_set
    have hAe : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff]
    filter_upwards [hAe] with t ht
    apply propext
    simp [le_iff_lt_or_eq, Ne.symm ht]
  rw [hRes]

/-- For a path on the actual filled WP source, control of the exterior
pieces gives the old distance bound for the whole path. Both caps and
arbitrary repeat crossings are accounted for with one uniform factor. -/
theorem actual_filled_old_edist_le_new_length_of_exterior :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ (γ : ℝ → FilledPoint C.lift.group), IsC1Curve (actualAtlas C) γ →
        ∀ a b : ℝ, a ≤ b →
        (∀ j, γ a ∉ filledCapInteriorSet C j) → (∀ j, γ b ∉ filledCapInteriorSet C j) →
        let q := (oldInclusionPartial C.lift.group).symm ∘ γ
        (∀ s t, a ≤ s → s ≤ t → t ≤ b →
          (∀ r ∈ Icc s t, ∀ j, γ r ∉ filledCapInteriorSet C j) →
          edist (q s) (q t) ≤ curveSegmentLength (actualWeight C) γ s t) →
        edist (q a) (q b) ≤ ENNReal.ofReal C₀ * curveSegmentLength (actualWeight C) γ a b := by
  obtain ⟨K,hK,hChord⟩ := actual_stock_cap_chord_le_any_path_segment
  let B := Real.sinh normInnerCut / (2 * capRadius)
  have hB : 0 < B := div_pos (Real.sinh_pos_iff.mpr normInnerCut_pos)
    (mul_pos (by norm_num) capRadius_positive)
  let C₀ := max 1 (B * K)
  refine ⟨C₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro γ hγ a b hab hStart hEnd q hExterior
  let U (j : Fin C.atlas.count) := γ ⁻¹' filledCapInteriorSet C j
  let μ : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal (curveSpeed (actualWeight C) γ r))
  have hOpen (j : Fin C.atlas.count) : IsOpen (U j) := (isOpen_filledCapInteriorSet C j).preimage hγ.1
  have hClosure (j : Fin C.atlas.count) : closure (U j) ⊆ γ ⁻¹' n1ClosedFilledCuspDisk C j :=
    closure_minimal (preimage_mono (interior_cap_subset_closed C j))
      ((isClosed_closedCap C j).preimage hγ.1)
  have hDis : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro r hri hrj
    exact Set.disjoint_left.mp (n1ClosedFilledCuspDisk_disjoint C hij) (hClosure i hri) (hClosure j hrj)
  have hFull : edist (q a) (q b) ≤ ENNReal.ofReal C₀ * μ (Ioc a b) := by
    apply edist_le_cost_of_finite_disjoint_open_excision q μ (ENNReal.ofReal C₀)
      U hOpen hDis Finset.univ a b hab (fun j _ => hStart j) (fun j _ => hEnd j)
    · intro s t hs hst ht hNo
      rw [show μ (Ioc s t) = _ from curve_timeMeasure_ioc C γ s t]
      refine (hExterior s t hs hst ht (fun r hr j => hNo r hr j (Finset.mem_univ _))).trans ?_
      calc
        _ = 1 * curveSegmentLength (actualWeight C) γ s t := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · intro j _ s t hs hst ht hsF htF
      have hsClose : s ∈ closure (U j) := hsF.1
      have htClose : t ∈ closure (U j) := htF.1
      have hsNo : s ∉ U j := fun hsIn => hsF.2 (by simpa only [(hOpen j).interior_eq] using hsIn)
      have htNo : t ∉ U j := fun htIn => htF.2 (by simpa only [(hOpen j).interior_eq] using htIn)
      obtain ⟨x,hx,hsSource,hsChart,hsNorm,hsOld⟩ :=
        old_projection_of_actual_cap_frontier C j (hClosure j hsClose) hsNo
      obtain ⟨y,hy,htSource,htChart,htNorm,htOld⟩ :=
        old_projection_of_actual_cap_frontier C j (hClosure j htClose) htNo
      have hEd : edist (q s) (q t) ≤ ENNReal.ofReal (B * ‖y - x‖) := by
        rw [edist_dist]
        change ENNReal.ofReal (dist ((oldInclusionPartial C.lift.group).symm (γ s))
          ((oldInclusionPartial C.lift.group).symm (γ t))) ≤ _
        rw [hsOld,htOld]
        exact ENNReal.ofReal_le_ofReal (old_cap_horocycle_dist_le_chord C.lift.group
          (sourceCuspEquiv C j) x y hsNorm htNorm)
      have hChord' : ENNReal.ofReal ‖y - x‖ ≤
          ENNReal.ofReal K * curveSegmentLength (actualWeight C) γ s t := by
        have hh := hChord Γ n C (sourceCuspEquiv C j) γ hγ s t hst hsSource htSource
          ((congrArg norm hsChart).trans hsNorm).le ((congrArg norm htChart).trans htNorm).le
        rwa [hsChart,htChart] at hh
      rw [show μ (Ioc s t) = _ from curve_timeMeasure_ioc C γ s t]
      refine hEd.trans ?_
      calc
        _ = ENNReal.ofReal B * ENNReal.ofReal ‖y - x‖ := ENNReal.ofReal_mul hB.le
        _ ≤ ENNReal.ofReal B * (ENNReal.ofReal K * curveSegmentLength (actualWeight C) γ s t) := by gcongr
        _ = ENNReal.ofReal (B * K) * curveSegmentLength (actualWeight C) γ s t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le]
        _ ≤ _ := by gcongr; exact le_max_right _ _
  rwa [show μ (Ioc a b) = _ from curve_timeMeasure_ioc C γ a b] at hFull

end WP.V5.Spectral.CuspDisk
