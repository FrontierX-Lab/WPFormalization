import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassOldCorePath

/-! The original noncompact filled metric is proper. A finite-length
competitor stays over a bounded old core, apart from the compact actual
caps that touch that core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

private theorem exists_group_old_core_point :
    ∃ x : OrbitSurface Γ, ∀ c, oldPoint Γ x ∉ groupFilledCapInterior Γ c := by
  classical
  by_cases hc : Nonempty (ParabolicCuspClass Γ)
  · obtain ⟨c⟩ := hc
    have hR : capRadius < fillRadius := cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut
    let u : ℂ := capRadius
    have hNorm : ‖u‖ = capRadius := by
      change ‖(capRadius:ℂ)‖ = capRadius
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos capRadius_positive]
    have hu : u ≠ 0 ∧ ‖u‖ < fillRadius :=
      ⟨norm_ne_zero_iff.mp (hNorm ▸ capRadius_positive.ne'),hNorm ▸ hR⟩
    let x := classDiskMap Γ fillCut fillCut_pos c ⟨u,hu⟩
    let z : FillDisk := punctureInclusion ⟨u,hu⟩
    have hz : centerChart Γ c z = oldPoint Γ x := centerChart_puncture Γ c _
    have hCap : oldPoint Γ x ∈ bufferedClosedCap Γ normInnerCut c := by
      rw [groupClosedCap_eq_range]
      exact ⟨⟨u,hNorm.le⟩,hz⟩
    refine ⟨x,?_⟩
    intro d hd
    by_cases hcd : c = d
    · subst d
      obtain ⟨v,hv,hz'⟩ := hd
      have h := centerChart_injective Γ c (hz'.trans hz.symm)
      change ‖v.val‖ < capRadius at hv
      rw [h] at hv
      exact (not_lt_of_ge hNorm.ge) hv
    · exact Set.disjoint_left.mp (groupClosedCaps_disjoint Γ hcd) hCap
        (groupInterior_subset_closedCap Γ d hd)
  · exact ⟨OrbitSurface.projection Γ UpperHalfPlane.I,fun c => (hc ⟨c⟩).elim⟩

private theorem last_group_cap_entry {γ : ℝ → FilledPoint Γ} (hγ : Continuous γ)
    (c : ParabolicCuspClass Γ)
    (h₀ : γ 0 ∉ groupFilledCapInterior Γ c) (h₁ : γ 1 ∈ groupFilledCapInterior Γ c) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ bufferedClosedCap Γ normInnerCut c ∧
      (∀ d, γ t ∉ groupFilledCapInterior Γ d) := by
  let U := γ ⁻¹' groupFilledCapInterior Γ c
  let F := Icc (0 : ℝ) 1 \ U
  have hF : IsCompact F := isCompact_Icc.diff ((isOpen_groupFilledCapInterior Γ c).preimage hγ)
  obtain ⟨t,ht,hm⟩ := hF.exists_isMaxOn ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩ continuous_id.continuousOn
  have ht₁ : t < 1 := lt_of_le_of_ne ht.1.2 (fun h => ht.2 (h.symm ▸ h₁))
  have hInside (s : ℝ) (hs : s ∈ Ioc t 1) : γ s ∈ groupFilledCapInterior Γ c := by
    by_contra h
    have hsF : s ∈ F := ⟨⟨ht.1.1.trans hs.1.le,hs.2⟩,h⟩
    exact (not_le_of_gt hs.1) (hm hsF)
  have hK : IsClosed (γ ⁻¹' bufferedClosedCap Γ normInnerCut c) :=
    (isCompact_bufferedClosedCap Γ normInnerCut_pos normInnerCut_lt_fillCut c).isClosed.preimage hγ
  have hKIncl := closure_minimal (show Ioc t 1 ⊆ γ ⁻¹' bufferedClosedCap Γ normInnerCut c from
    fun s hs => groupInterior_subset_closedCap Γ c (hInside s hs)) hK
  have hK₀ : γ t ∈ bufferedClosedCap Γ normInnerCut c :=
    hKIncl (by rw [closure_Ioc ht₁.ne]; exact ⟨le_rfl,ht₁.le⟩)
  refine ⟨t,ht.1,hK₀,?_⟩
  intro d hd
  by_cases hcd : c = d
  · subst d
    exact ht.2 hd
  · exact Set.disjoint_left.mp (groupClosedCaps_disjoint Γ hcd) hK₀
      (groupInterior_subset_closedCap Γ d hd)

/-- The filled part retained from an old set consists of the old points
together with the whole original closed cap for every tail it meets. -/
def retainedFilledCarrier (K : Set (OrbitSurface Γ)) : Set (FilledPoint Γ) :=
  oldPoint Γ '' K ∪
    ⋃ c ∈ {c : ParabolicCuspClass Γ | (closure (cuspClassRegionAt Γ normInnerCut c) ∩ K).Nonempty},
      bufferedClosedCap Γ normInnerCut c

/-- The actual bounded ball of the original filled metric over a root
outside the open caps sits over one finite old radius, with a uniform
linear coefficient across all actual source groups. -/
theorem group_closedBall_cover_of_core :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ],
      ∀ (x : OrbitSurface G) (_hx : ∀ c, oldPoint G x ∉ groupFilledCapInterior G c) (R : ℝ),
      letI := groupMetric G
      closedBall (oldPoint G x) R ⊆ retainedFilledCarrier G (closedBall x (C*(max 0 R + 1))) := by
  obtain ⟨C,hC,hBound⟩ := group_old_edist_le_any_filled_curve_uniform
  refine ⟨C,hC,?_⟩
  intro G instD instF x hx R
  let : DiscreteTopology G := instD
  let : IsCancelSMul G ℍ := instF
  let := groupMetric G
  let L := max 0 R + 1
  have hL : 0 < L := zero_lt_one.trans_le (le_add_of_nonneg_left (le_max_left _ _))
  let K := closedBall x (C*L)
  change closedBall (oldPoint G x) R ⊆ retainedFilledCarrier G K
  unfold retainedFilledCarrier
  intro y hy
  have hOldDist := (groupMetric_edist G (oldPoint G x) y)
  rw [edist_dist] at hOldDist
  have hlt : intrinsicEDist (groupActualWeight G) (oldPoint G x) y < ENNReal.ofReal L := by
    rw [← hOldDist]
    apply (ENNReal.ofReal_lt_ofReal_iff hL).mpr
    have hh : dist y (oldPoint G x) ≤ R := mem_closedBall.mp hy
    rw [dist_comm]
    exact hh.trans_lt ((le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  simp only [intrinsicEDist,iInf_lt_iff] at hlt
  obtain ⟨γ,hγ,hγ₀,hγ₁,hLen⟩ := hlt
  let q := (oldInclusionPartial G).symm ∘ γ
  have hOld (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hOut : ∀ c, γ t ∉ groupFilledCapInterior G c) : q t ∈ K := by
    have hd := hBound G γ hγ 0 t ht.1 (fun c => hγ₀.symm ▸ hx c) hOut
    have hq : q 0 = x := by
      change (oldInclusionPartial G).symm (γ 0) = x
      rw [hγ₀,oldPartial_symm_oldPoint]
    change edist (q 0) (q t) ≤ ENNReal.ofReal C * curveSegmentLength (groupActualWeight G) γ 0 t at hd
    rw [hq] at hd
    have hc : curveSegmentLength (groupActualWeight G) γ 0 t ≤ curveLength (groupActualWeight G) γ := by
      unfold curveSegmentLength curveLength
      exact lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
    have hd' : edist x (q t) ≤ ENNReal.ofReal (C*L) := by
      rw [ENNReal.ofReal_mul hC.le]
      exact hd.trans (by gcongr; exact hc.trans hLen.le)
    apply mem_closedBall.mpr
    rw [edist_dist,dist_comm] at hd'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hL.le)).mp hd'
  by_cases hOut : ∀ c, y ∉ groupFilledCapInterior G c
  · have hyOld := outside_group_cap_interiors_is_old G y hOut
    refine Or.inl ⟨q 1,hOld 1 ⟨zero_le_one,le_rfl⟩ (fun c => hγ₁.symm ▸ hOut c),?_⟩
    change oldPoint G ((oldInclusionPartial G).symm (γ 1)) = y
    rw [hγ₁]
    exact hyOld.symm
  · obtain ⟨c,hc⟩ := not_forall.mp hOut
    have hc : y ∈ groupFilledCapInterior G c := not_not.mp hc
    obtain ⟨t,ht,hCap,hExit⟩ := last_group_cap_entry G hγ.1 c
      (hγ₀.symm ▸ hx c) (hγ₁.symm ▸ hc)
    have hqK := hOld t ht hExit
    have hqt : oldPoint G (q t) = γ t := (outside_group_cap_interiors_is_old G (γ t) hExit).symm
    have hTouch : q t ∈ closure (cuspClassRegionAt G normInnerCut c) := by
      rw [← oldPoint_preimage_bufferedClosedCap G normInnerCut c]
      change oldPoint G (q t) ∈ bufferedClosedCap G normInnerCut c
      rw [hqt]
      exact hCap
    exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr
      ⟨⟨q t,hTouch,hqK⟩,groupInterior_subset_closedCap G c hc⟩⟩)

private theorem metric_ball_in_group_old_piece_with_caps (x : OrbitSurface Γ)
    (hx : ∀ c, oldPoint Γ x ∉ groupFilledCapInterior Γ c) (R : ℝ) :
    letI := groupMetric Γ
    ∃ K : Set (FilledPoint Γ), IsCompact K ∧ closedBall (oldPoint Γ x) R ⊆ K := by
  let := groupMetric Γ
  obtain ⟨C,_,hCover⟩ := group_closedBall_cover_of_core
  let K := closedBall x (C * (max 0 R + 1))
  refine ⟨retainedFilledCarrier Γ K,?_,hCover Γ x hx R⟩
  exact compact_old_piece_with_touching_caps Γ normInnerCut_pos normInnerCut_lt_fillCut (isCompact_closedBall x _)

/-- The actual intrinsic metric on the complete filled source is proper.
The statement uses the original cusp quotient of arbitrary area. -/
theorem groupMetric_proper : letI := groupMetric Γ; ProperSpace (FilledPoint Γ) := by
  let := groupMetric Γ
  obtain ⟨x,hx⟩ := exists_group_old_core_point Γ
  refine ProperSpace.of_seq_closedBall (x := oldPoint Γ x) (r := fun r : ℝ => r) tendsto_id ?_
  apply Eventually.of_forall
  intro r
  obtain ⟨K,hK,hSub⟩ := metric_ball_in_group_old_piece_with_caps Γ x hx r
  exact hK.of_isClosed_subset isClosed_closedBall hSub

/-- The noncompact modified source is complete in its literal path
metric. -/
theorem groupMetric_complete : letI := groupMetric Γ; CompleteSpace (FilledPoint Γ) := by
  let := groupMetric Γ
  let : ProperSpace (FilledPoint Γ) := groupMetric_proper Γ
  infer_instance

end WP.V5.Spectral.ActualFilledNormal
