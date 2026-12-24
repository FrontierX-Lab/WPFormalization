import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.ActualHyperbolicRadialArea

/-! The actual unit-depth swaths from Appendix Y.5 control the projected
boundary mass on every bounded ball of the full infinite surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace WP.Geometry.HyperbolicCusps
open Set Function Metric MeasureTheory HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

private theorem unit_swath_volume (depth : ℝ) (hdepth : 0 < depth) (U : Set ℝ) (hU : MeasurableSet U) :
    volume (UpperHalfPlane.re ⁻¹' U ∩ (horoballStrip 1 1 \ horoballStrip 1 (Real.exp depth))) =
      ENNReal.ofReal (1 - Real.exp (-depth)) * (volume.restrict (Ico 0 1)) U := by
  let B := UpperHalfPlane.re ⁻¹' U
  let S : ℝ → Set ℍ := fun Y => B ∩ horoballStrip 1 Y
  let m := (volume.restrict (Ico (0:ℝ) 1)) U
  have hm : m ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (Set.subset_univ U))
    rw [Measure.restrict_apply_univ,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hA : ∀ Y : ℝ, 0 < Y → volume (S Y) = ENNReal.ofReal (1/Y) * m := by
    intro Y hY
    have h := congrArg (fun μ : Measure ℝ => μ U) (map_horizontal_horoballStrip 1 Y hY)
    rw [Measure.map_apply UpperHalfPlane.continuous_re.measurable hU,
      Measure.restrict_apply (UpperHalfPlane.continuous_re.measurable hU),Measure.smul_apply,smul_eq_mul] at h
    exact h
  have hES : S (Real.exp depth) ⊆ S 1 := by
    intro z hz
    have hE : (1:ℝ) ≤ Real.exp depth := Real.one_le_exp hdepth.le
    exact ⟨hz.1,hz.2.1,hE.trans_lt hz.2.2⟩
  have hDM : MeasurableSet (S (Real.exp depth)) :=
    (UpperHalfPlane.continuous_re.measurable hU).inter (measurableSet_horoballStrip _ _)
  have hDf : volume (S (Real.exp depth)) ≠ ⊤ := by
    rw [hA _ (Real.exp_pos depth)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
  have he : B ∩ (horoballStrip 1 1 \ horoballStrip 1 (Real.exp depth)) = S 1 \ S (Real.exp depth) := by
    ext z
    simp only [S,mem_inter_iff,mem_sdiff]
    tauto
  change volume (B ∩ _) = ENNReal.ofReal (1 - Real.exp (-depth)) * m
  rw [he,measure_sdiff hES hDM.nullMeasurableSet hDf,
    hA _ (by norm_num : (0:ℝ)<1),hA _ (Real.exp_pos depth),Real.exp_neg,one_div,
    ENNReal.ofReal_sub 1 (inv_nonneg.mpr (Real.exp_pos depth).le),ENNReal.sub_mul (fun _ _ => hm)]
  norm_num

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The part of the depth-`depth` open cusp swaths whose vertical feet belong
to a specified Borel set on the physical surface. -/
def unitSwathPreimageAt (depth : ℝ) (P : ParabolicCuspClass Γ → SL(2,ℝ)) (B : Set (OrbitSurface Γ)) :
    Set (OrbitSurface Γ) :=
  ⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) ''
    (UpperHalfPlane.re ⁻¹' (physicalHorocyclePoint Γ (P c) 1 (by norm_num) ⁻¹' B) ∩
      (horoballStrip 1 1 \ horoballStrip 1 (Real.exp depth))))

/-- The original depth-one specialization of the physical swath. -/
def unitSwathPreimage (P : ParabolicCuspClass Γ → SL(2,ℝ)) (B : Set (OrbitSurface Γ)) :
    Set (OrbitSurface Γ) := unitSwathPreimageAt Γ 1 P B

/-- The original projected measure can be evaluated on every Borel target
from any positive depth of old area above the vertical foot. This includes the
arclength contribution of the whole cusp tail exactly. -/
theorem actual_complete_unit_cusp_projected_area_readout_at_depth
    (depth : ℝ) (hdepth : 0 < depth) :
    ∃ (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
      (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
        inFrame (P c) (g c).val = -unipotent 1) ∧
      Measurable T ∧
      (∀ c z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
      let C (c : ParabolicCuspClass Γ) :=
        OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
      (∀ x, (∀ c, x ∉ C c) → T x = x) ∧
      range T = (⋃ c, C c)ᶜ ∧
      IsClosed ((⋃ c, C c)ᶜ) ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (⋃ c, C c)ᶜ +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      ∀ B : Set (OrbitSurface Γ), MeasurableSet B →
        MeasurableSet (unitSwathPreimageAt Γ depth P B) ∧
        (∀ o R, B ⊆ closedBall o R → unitSwathPreimageAt Γ depth P B ⊆ closedBall o (R+depth)) ∧
        Measure.map T (OrbitSurface.area Γ) B =
          OrbitSurface.area Γ (B ∩ (⋃ c, C c)ᶜ) +
            (ENNReal.ofReal (1 - Real.exp (-depth)))⁻¹ * OrbitSurface.area Γ (unitSwathPreimageAt Γ depth P B) := by
  classical
  obtain ⟨g,P,hClass,hFrame,T,hT,hVert,hId,hRange,hClosed,hArea⟩ := actual_complete_unit_cusp_projection_area Γ
  refine ⟨g,P,T,hClass,hFrame,hT,hVert,hId,hRange,hClosed,hArea,?_⟩
  let ι := ParabolicCuspClass Γ
  let : Countable ι := Function.Surjective.countable (f := Quotient.mk (parabolicCuspSetoid Γ)) Quotient.mk_surjective
  let C (c : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
  let μ := OrbitSurface.area Γ
  let a := ENNReal.ofReal (1 - Real.exp (-depth))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hdepth)))).ne'
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hInj (c : ι) := actual_unit_cusp_period_injective Γ (P c) (g c).val (g c).property (hFrame c)
  have hDis : Pairwise (Disjoint on C) := by
    intro c d hcd
    have hDistinct : ¬ ∃ b : Γ, (g d).val = b * (g c).val * b⁻¹ ∨ (g d).val = b * (g c).val⁻¹ * b⁻¹ := by
      intro he
      have h := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
      rw [hClass c,hClass d] at h
      exact hcd h
    exact actual_distinct_unit_cusp_disjoint Γ (P c) (P d) _ _ (g c).property (g d).property
      (hFrame c) (hFrame d) hDistinct
  intro B hB
  let U (c : ι) := physicalHorocyclePoint Γ (P c) 1 (by norm_num) ⁻¹' B
  let S (c : ι) := UpperHalfPlane.re ⁻¹' U c ∩ (horoballStrip 1 1 \ horoballStrip 1 (Real.exp depth))
  let D (c : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' S c)
  let ν (c : ι) := physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)
  have hU (c : ι) : MeasurableSet (U c) := (continuous_physicalHorocyclePoint Γ (P c) 1 (by norm_num)).measurable hB
  have hS (c : ι) : MeasurableSet (S c) :=
    (UpperHalfPlane.continuous_re.measurable (hU c)).inter
      ((measurableSet_horoballStrip 1 1).diff (measurableSet_horoballStrip 1 (Real.exp depth)))
  have hFrameSet (c : ι) : MeasurableSet ((fun z : ℍ => P c • z) '' S c) :=
    (Homeomorph.smul (P c) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr (hS c)
  have hSSub (c : ι) : S c ⊆ horoballStrip 1 1 := fun _ hz => hz.2.1
  have hD (c : ι) : MeasurableSet (D c) := (hFrameSet c).image_of_continuousOn_injOn
    (OrbitSurface.continuous_projection Γ).continuousOn ((hInj c).mono (image_mono (hSSub c)))
  have hDD : Pairwise (Disjoint on D) := fun c d hcd =>
    (hDis hcd).mono (image_mono (image_mono (hSSub c))) (image_mono (image_mono (hSSub d)))
  have hDE (c : ι) : μ (D c) = a * ν c B := by
    have hA := OrbitSurface.area_image Γ (hFrameSet c) ((hInj c).mono (image_mono (hSSub c)))
    calc
      _ = volume ((Matrix.SpecialLinearGroup.mapGL ℝ (P c)) • S c) := hA
      _ = a * (volume.restrict (Ico (0:ℝ) 1)) (U c) := by
        rw [measure_smul]
        exact unit_swath_volume depth hdepth (U c) (hU c)
      _ = _ := by
        dsimp only [ν,physicalHorocycleArclength]
        rw [Measure.map_apply (continuous_physicalHorocyclePoint Γ (P c) 1 (by norm_num)).measurable hB]
        change _ = a * ((ENNReal.ofReal (1/1) • volume.restrict (Ico (0:ℝ) 1)) (U c))
        rw [Measure.smul_apply,smul_eq_mul,div_one,ENNReal.ofReal_one,one_mul]
  have hContains (o : OrbitSurface Γ) (R : ℝ) (hSmall : B ⊆ closedBall o R) :
      unitSwathPreimageAt Γ depth P B ⊆ closedBall o (R+depth) := by
    intro x hx
    obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    let w : ℍ := ⟨⟨z.re,1⟩,by norm_num⟩
    have hFoot : OrbitSurface.projection Γ (P c • w) ∈ closedBall o R := hSmall hz.1
    have hHeight : z.im ≤ Real.exp depth := by
      by_contra! hh
      exact hz.2.2 ⟨hz.2.1.1,hh⟩
    have hl : Real.log z.im ≤ depth := (Real.log_le_iff_le_exp z.im_pos).mpr hHeight
    have he := OrbitSurface.dist_projection_le Γ (P c • z) (P c • w)
    rw [(isometry_smul ℍ (P c)).dist_eq, UpperHalfPlane.dist_of_re_eq (z := z) (w := w) rfl,
      Real.dist_eq,show w.im = 1 from rfl,Real.log_one,sub_zero,
      abs_of_nonneg (Real.log_nonneg hz.2.1.2.le)] at he
    exact mem_closedBall.mpr ((dist_triangle _ (OrbitSurface.projection Γ (P c • w)) _).trans
      (by linarith [mem_closedBall.mp hFoot]))
  refine ⟨MeasurableSet.iUnion hD,hContains,?_⟩
  have hSw : μ (unitSwathPreimageAt Γ depth P B) = a * ∑' c, ν c B := by
    change μ (⋃ c, D c) = _
    rw [measure_iUnion hDD hD,show (fun c => μ (D c)) = (fun c => a * ν c B) from funext hDE,
      ENNReal.tsum_mul_left]
  change (Measure.map T μ) B = μ (B ∩ (⋃ c, C c)ᶜ) + a⁻¹ * μ (unitSwathPreimageAt Γ depth P B)
  rw [hArea,Measure.add_apply,Measure.restrict_apply hB,Measure.sum_apply _ hB,hSw,←mul_assoc,
    ENNReal.inv_mul_cancel ha ha',one_mul]

/-- The original projected measure can be evaluated on every Borel target
from one unit of old area below the vertical foot. This includes the
arclength contribution of the whole cusp tail exactly. -/
theorem actual_complete_unit_cusp_projected_area_readout :
    ∃ (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
      (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
        inFrame (P c) (g c).val = -unipotent 1) ∧
      Measurable T ∧
      (∀ c z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
      let C (c : ParabolicCuspClass Γ) :=
        OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
      (∀ x, (∀ c, x ∉ C c) → T x = x) ∧
      range T = (⋃ c, C c)ᶜ ∧
      IsClosed ((⋃ c, C c)ᶜ) ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (⋃ c, C c)ᶜ +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      ∀ B : Set (OrbitSurface Γ), MeasurableSet B →
        MeasurableSet (unitSwathPreimage Γ P B) ∧
        (∀ o R, B ⊆ closedBall o R → unitSwathPreimage Γ P B ⊆ closedBall o (R+1)) ∧
        Measure.map T (OrbitSurface.area Γ) B =
          OrbitSurface.area Γ (B ∩ (⋃ c, C c)ᶜ) +
            (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹ * OrbitSurface.area Γ (unitSwathPreimage Γ P B) := by
  simpa only [unitSwathPreimage] using
    actual_complete_unit_cusp_projected_area_readout_at_depth Γ 1 (by norm_num)

/-- The projected area of the entire actual cusp catalog is locally finite.
The explicit bound is the original Appendix Y.5 unit-depth estimate. -/
theorem actual_complete_unit_cusp_projected_area_locally_finite :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ),
      Measurable T ∧
      (∀ c z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
      let C (c : ParabolicCuspClass Γ) :=
        OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (⋃ c, C c)ᶜ +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      (∀ (o : OrbitSurface Γ) (R : ℝ),
        Measure.map T (OrbitSurface.area Γ) (closedBall o R) ≤
          OrbitSurface.area Γ (closedBall o R) +
            (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹ * OrbitSurface.area Γ (closedBall o (R+1))) ∧
      IsLocallyFiniteMeasure (Measure.map T (OrbitSurface.area Γ)) := by
  obtain ⟨_,P,T,_,_,hT,hVert,_,_,_,hArea,hRead⟩ := actual_complete_unit_cusp_projected_area_readout Γ
  have hBound (o : OrbitSurface Γ) (R : ℝ) :
      Measure.map T (OrbitSurface.area Γ) (closedBall o R) ≤ OrbitSurface.area Γ (closedBall o R) +
        (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹ * OrbitSurface.area Γ (closedBall o (R+1)) := by
    obtain ⟨_,hSub,hEq⟩ := hRead (closedBall o R) isClosed_closedBall.measurableSet
    rw [hEq]
    have hMass := measure_mono (μ := OrbitSurface.area Γ) (hSub o R Subset.rfl)
    exact add_le_add (measure_mono inter_subset_left) (by gcongr)
  refine ⟨P,T,hT,hVert,hArea,hBound,⟨fun o => ⟨closedBall o 1,closedBall_mem_nhds o (by norm_num),?_⟩⟩⟩
  have ha : ENNReal.ofReal (1 - Real.exp (-1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
  apply (hBound o 1).trans_lt
  apply ENNReal.add_lt_top.mpr
  exact ⟨lt_top_iff_ne_top.mpr (OrbitSurface.area_closedBall_ne_top Γ o _),ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr ha))
    (lt_top_iff_ne_top.mpr (OrbitSurface.area_closedBall_ne_top Γ o _))⟩

end WP.Geometry.HyperbolicCusps
