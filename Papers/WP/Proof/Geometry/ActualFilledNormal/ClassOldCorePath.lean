import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassMetric
import Papers.WP.Proof.Geometry.ActualCuspDisk.ExteriorLength

/-! A single actual C¹ curve only meets finitely many cap disks, even on
the infinite source. This permits the original finite excursion proof on
the same curve without a global finite cusp catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

theorem outside_group_cap_interiors_is_old (p : FilledPoint Γ)
    (hp : ∀ c, p ∉ groupFilledCapInterior Γ c) :
    p = oldPoint Γ ((oldInclusionPartial Γ).symm p) := by
  cases p with
  | inl x =>
    exact congrArg (oldPoint Γ) (oldPartial_symm_oldPoint Γ x).symm
  | inr c =>
    exfalso
    apply hp c
    have h₀ : ‖(0 : ℂ)‖ < fillRadius := norm_zero.trans_lt (cuspDiskRadius_pos fillCut)
    refine ⟨⟨0,h₀⟩,norm_zero.trans_lt capRadius_positive,?_⟩
    change centerChart Γ c ⟨0,h₀⟩ = newPoint Γ c
    simp [centerChart]

private theorem group_old_factor_ge_one_outside (x : OrbitSurface Γ)
    (hx : ∀ c, oldPoint Γ x ∉ groupFilledCapInterior Γ c) :
    1 ≤ groupModifiedOldFactor Γ x := by
  have hOne (c : ParabolicCuspClass Γ) : classCapFactor Γ c x = 1 :=
    classCapFactor_eq_one_not_inner Γ c x (fun h => hx c ((oldPoint_mem_groupFilledCapInterior Γ c x).mpr h))
  have hCap : groupCapFactor Γ x = 1 := by
    simp only [groupCapFactor,hOne,sub_self,tsum_zero,add_zero]
  rw [groupModifiedOldFactor,hCap,one_mul]
  exact WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor_ge_one Γ x

theorem group_exterior_old_edist_le_curveSegment
    (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ) (a b : ℝ) (hab : a ≤ b)
    (hOutside : ∀ t ∈ Icc a b, ∀ c, γ t ∉ groupFilledCapInterior Γ c) :
    let q := (oldInclusionPartial Γ).symm ∘ γ
    edist (q a) (q b) ≤ curveSegmentLength W γ a b := by
  apply exterior_old_edist_le_curveSegment_of_readout Γ A W γ hγ
    (group_curveSpeed_continuous Γ γ hγ) (groupPointCoefficient Γ)
    (groupModifiedOldFactor Γ) (fun _ _ => rfl) (groupModifiedOldFactor_positive Γ)
    (group_curve_speed_readout Γ γ hγ) a b hab
  intro t ht
  have hOld := outside_group_cap_interiors_is_old Γ (γ t) (hOutside t ht)
  refine ⟨hOld,?_⟩
  apply group_old_factor_ge_one_outside Γ
  intro c
  rw [← hOld]
  exact hOutside t ht c

private theorem group_curve_timeMeasure_ioc (γ : ℝ → FilledPoint Γ) (a b : ℝ) :
    (volume.withDensity (fun t => ENNReal.ofReal (curveSpeed W γ t))) (Ioc a b) =
      curveSegmentLength W γ a b := by
  rw [withDensity_apply _ measurableSet_Ioc]
  unfold curveSegmentLength
  have hRes : (volume : Measure ℝ).restrict (Ioc a b) = volume.restrict (Icc a b) := by
    apply Measure.restrict_congr_set
    have hAe : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff]
    filter_upwards [hAe] with t ht
    apply propext
    simp [le_iff_lt_or_eq,Ne.symm ht]
  rw [hRes]

/-- Exterior-to-exterior old distance is bounded by new length, even
with infinitely many cap classes on the surface and repeat crossings. -/
theorem group_old_edist_le_any_filled_curve_uniform :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ],
      ∀ (γ : ℝ → FilledPoint G), IsC1Curve (groupActualAtlas G) γ →
        ∀ a b : ℝ, a ≤ b →
        (∀ c, γ a ∉ groupFilledCapInterior G c) → (∀ c, γ b ∉ groupFilledCapInterior G c) →
        let q := (oldInclusionPartial G).symm ∘ γ
        edist (q a) (q b) ≤ ENNReal.ofReal C₀ * curveSegmentLength (groupActualWeight G) γ a b := by
  classical
  obtain ⟨K,hK,hChord⟩ := stock_cap_chord_le_any_original_path_segment
  let B := Real.sinh normInnerCut / (2 * capRadius)
  have hB : 0 < B := div_pos (Real.sinh_pos_iff.mpr normInnerCut_pos)
    (mul_pos (by norm_num) capRadius_positive)
  let C₀ := max 1 (B*K)
  refine ⟨C₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro G instD instF γ hγ a b hab hStart hEnd q
  let : DiscreteTopology G := instD
  let : IsCancelSMul G ℍ := instF
  let T := γ '' Icc a b
  have hT : IsCompact T := isCompact_Icc.image hγ.1
  let U := fun c : ParabolicCuspClass G => γ ⁻¹' groupFilledCapInterior G c
  let μ : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (curveSpeed (groupActualWeight G) γ t))
  have hFin := LocallyFinite.finite_nonempty_inter_compact
    (locallyFinite_bufferedClosedCaps G normInnerCut_pos normInnerCut_lt_fillCut) hT
  let S := hFin.toFinset
  have hAll (t : ℝ) (ht : t ∈ Icc a b) (c : ParabolicCuspClass G) (hc : t ∈ U c) : c ∈ S :=
    hFin.mem_toFinset.mpr ⟨γ t,groupInterior_subset_closedCap G c hc,⟨t,ht,rfl⟩⟩
  have hOpen (c : ParabolicCuspClass G) : IsOpen (U c) :=
    (isOpen_groupFilledCapInterior G c).preimage hγ.1
  have hClosure (c : ParabolicCuspClass G) : closure (U c) ⊆ γ ⁻¹' bufferedClosedCap G normInnerCut c :=
    closure_minimal (preimage_mono (groupInterior_subset_closedCap G c))
      ((isCompact_bufferedClosedCap G normInnerCut_pos normInnerCut_lt_fillCut c).isClosed.preimage hγ.1)
  have hDis : Pairwise (fun c d => Disjoint (closure (U c)) (closure (U d))) := by
    intro c d hne
    exact (groupClosedCaps_disjoint G hne).preimage γ |>.mono (hClosure c) (hClosure d)
  rw [← group_curve_timeMeasure_ioc G γ a b]
  apply edist_le_cost_of_finite_disjoint_open_excision q μ (ENNReal.ofReal C₀)
    U hOpen hDis S a b hab (fun c _ => hStart c) (fun c _ => hEnd c)
  · intro s t hs hst ht hNo
    rw [show μ (Ioc s t) = _ from group_curve_timeMeasure_ioc G γ s t]
    have hOut (r : ℝ) (hr : r ∈ Icc s t) (c : ParabolicCuspClass G) : r ∉ U c :=
      fun h => hNo r hr c (hAll r (Icc_subset_Icc hs ht hr) c h) h
    refine (group_exterior_old_edist_le_curveSegment G γ hγ s t hst hOut).trans ?_
    calc
      _ = 1 * curveSegmentLength (groupActualWeight G) γ s t := (one_mul _).symm
      _ ≤ _ := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · intro c _ s t _ hst _ hs ht
    have hsNo : s ∉ U c := fun h => hs.2 ((hOpen c).interior_eq.symm ▸ h)
    have htNo : t ∉ U c := fun h => ht.2 ((hOpen c).interior_eq.symm ▸ h)
    obtain ⟨x,hx,hsSource,hsChart,hsNorm,hsOld⟩ :=
      old_projection_of_group_cap_frontier G c (hClosure c hs.1) hsNo
    obtain ⟨y,hy,htSource,htChart,htNorm,htOld⟩ :=
      old_projection_of_group_cap_frontier G c (hClosure c ht.1) htNo
    have hEd : edist (q s) (q t) ≤ ENNReal.ofReal (B * ‖y-x‖) := by
      rw [edist_dist]
      change ENNReal.ofReal (dist ((oldInclusionPartial G).symm (γ s))
        ((oldInclusionPartial G).symm (γ t))) ≤ _
      rw [hsOld,htOld]
      exact ENNReal.ofReal_le_ofReal (old_cap_horocycle_dist_le_chord G c x y hsNorm htNorm)
    have hLocal (α : ℝ → FilledPoint G) (hα : IsC1Curve (groupActualAtlas G) α) (d : ParabolicCuspClass G)
        (r : ℝ) (hr : α r ∈ (chartAt ℂ (newPoint G d)).source) :=
      group_curve_speed_readout G α hα (newPoint G d) r hr
    have h := hChord G (groupActualAtlas G) (groupActualWeight G) hLocal c γ hγ s t hst hsSource htSource
      ((congrArg norm hsChart).trans hsNorm).le ((congrArg norm htChart).trans htNorm).le
    rw [hsChart,htChart] at h
    rw [show μ (Ioc s t) = _ from group_curve_timeMeasure_ioc G γ s t]
    refine hEd.trans ?_
    calc
      _ = ENNReal.ofReal B * ENNReal.ofReal ‖y-x‖ := ENNReal.ofReal_mul hB.le
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal K * curveSegmentLength (groupActualWeight G) γ s t) := by gcongr
      _ = ENNReal.ofReal (B*K) * curveSegmentLength (groupActualWeight G) γ s t := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hB.le]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The uniform comparison specialized to the given original surface. -/
theorem group_old_edist_le_any_filled_curve :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (γ : ℝ → FilledPoint Γ), IsC1Curve A γ →
      ∀ a b : ℝ, a ≤ b →
      (∀ c, γ a ∉ groupFilledCapInterior Γ c) → (∀ c, γ b ∉ groupFilledCapInterior Γ c) →
      let q := (oldInclusionPartial Γ).symm ∘ γ
      edist (q a) (q b) ≤ ENNReal.ofReal C₀ * curveSegmentLength W γ a b := by
  obtain ⟨C,hC,hBound⟩ := group_old_edist_le_any_filled_curve_uniform
  exact ⟨C,hC,hBound Γ⟩

end WP.V5.Spectral.ActualFilledNormal
