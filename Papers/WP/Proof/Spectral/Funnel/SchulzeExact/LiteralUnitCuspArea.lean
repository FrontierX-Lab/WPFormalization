import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingAreaMeasure
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.CuspCyclicDomain
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The complete width-one original cusp has the same physical
`da dθ` as the retained side of the signed positive model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private def cuspHeightAngle (z : ℍ) : ℝ × ℝ := (z.im,z.re)

private def cuspAreaAngle (z : ℍ) : ℝ × ℝ := (z.im⁻¹,z.re)

def fixedPositiveCuspPeriodArea : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ico (0 : ℝ) 1))

private theorem cusp_height_angle_measurePreserving :
    MeasurePreserving cuspHeightAngle volume
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
        (fun y : ℝ => ENNReal.ofReal ((y^2)⁻¹)) |>.prod (volume : Measure ℝ)) := by
  let E : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd.trans (MeasurableEquiv.prodComm)
  let S := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let f (y : ℝ) := ENNReal.ofReal ((y^2)⁻¹)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)
  have hE : MeasurePreserving E (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).comp Complex.volume_preserving_equiv_real_prod
  have hEs : ∀ w : ℂ, E w = (w.im,w.re) := fun _ => rfl
  have hC : Measurable cuspHeightAngle := E.measurable.comp UpperHalfPlane.measurable_coe
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  refine ⟨hC,?_⟩
  apply Measure.ext
  intro U hU
  have hIm : UpperHalfPlane.coe '' (cuspHeightAngle ⁻¹' U) = E ⁻¹' (U ∩ S) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      change E (z : ℂ) ∈ U ∩ S
      exact ⟨hz,⟨z.im_pos,mem_univ _⟩⟩
    · intro hw
      obtain ⟨hW,hWs⟩ : E w ∈ U ∧ E w ∈ S := hw
      refine ⟨⟨w,?_⟩,hW,rfl⟩
      exact hWs.1
  have hProd : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict S := by
    change _ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [Measure.map_apply hC hU,UpperHalfPlane.volume_eq_lintegral,hIm,
    prod_withDensity_left hf,hProd,withDensity_apply _ hU,Measure.restrict_restrict hU]
  rw [← hE.setLIntegral_comp_preimage_emb E.measurableEmbedding (fun v => f v.1) (U ∩ S)]
  apply setLIntegral_congr_fun (E.measurable (hU.inter hS))
  intro w _
  change (((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = f (E w).1
  rw [WP.Geometry.HyperbolicArea.density_eq_ofReal,hEs]
  simp only [f,one_div]

private theorem cusp_area_angle_measurePreserving :
    MeasurePreserving cuspAreaAngle volume
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
  (zero_pinching_radial_measure_preserving.prod (MeasurePreserving.id volume)).comp
    cusp_height_angle_measurePreserving

private theorem cusp_area_angle_embedding : MeasurableEmbedding cuspAreaAngle := by
  let E : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd.trans (MeasurableEquiv.prodComm)
  let F := (MeasurableEquiv.inv ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  exact (F.measurableEmbedding.comp E.measurableEmbedding).comp
    UpperHalfPlane.measurableEmbedding_coe

private theorem cusp_period_angle_measurePreserving :
    MeasurePreserving cuspAreaAngle ((volume : Measure ℍ).restrict {z | z.re ∈ Ico (0 : ℝ) 1})
      fixedPositiveCuspPeriodArea := by
  let U : Set (ℝ × ℝ) := univ ×ˢ Ico (0 : ℝ) 1
  have h := cusp_area_angle_embedding.restrict_map (volume : Measure ℍ) U
  rw [cusp_area_angle_measurePreserving.map_eq,← Measure.prod_restrict,Measure.restrict_univ] at h
  have hPre : cuspAreaAngle ⁻¹' U = {z : ℍ | z.re ∈ Ico (0 : ℝ) 1} := by
    ext z
    change (z.im⁻¹,z.re) ∈ (univ : Set ℝ) ×ˢ Ico 0 1 ↔ z.re ∈ Ico 0 1
    simp
  rw [hPre] at h
  exact ⟨cusp_area_angle_embedding.measurable,h.symm⟩

/-- The width-one chart of the actual complete cusp is a fundamental
domain for the literal primitive cyclic subgroup. -/
theorem original_unit_cusp_period_isFundamentalDomain (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1) :
    IsFundamentalDomain (Subgroup.zpowers g)
      ((fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}) volume := by
  let H := Subgroup.zpowers g
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let D := (fun z : ℍ => P • z) '' S
  have hS : MeasurableSet S := UpperHalfPlane.continuous_re.measurable measurableSet_Ico
  have hD : MeasurableSet D := (Homeomorph.smul P).measurableEmbedding.measurableSet_image.mpr hS
  refine IsFundamentalDomain.mk' hD.nullMeasurableSet fun z => ?_
  let x := P⁻¹ • z
  have hZ : P • x = z := by simp [x]
  have hMem (n : ℤ) : g^n • z ∈ D ↔ x.re+(n : ℝ) ∈ Ico 0 1 := by
    rw [← hZ,framed_parabolic_zpow P g 1 hForm,mul_one]
    rw [(isometry_smul ℍ P).injective.mem_set_image]
    change ((n : ℝ) +ᵥ x).re ∈ Ico 0 1 ↔ _
    rw [UpperHalfPlane.vadd_re,add_comm]
  obtain ⟨n,hn⟩ := exists_integer_horizontal_reduce 1 x.re (by norm_num)
  have hn' : x.re+(n : ℝ) ∈ Ico 0 1 := by simpa only [mul_one,abs_one] using hn
  refine ⟨⟨g^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩,(hMem n).mpr hn',?_⟩
  rintro ⟨u,hu⟩ huD
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hm := (hMem m).mp huD
  have hShift : (x.re+(n : ℝ))+((m-n : ℤ) : ℝ)*1 ∈ Ico 0 |(1:ℝ)| := by
    have hAdd : x.re + (n : ℝ) + ((m : ℝ) - (n : ℝ)) = x.re + (m : ℝ) := by ring
    simpa only [mul_one,abs_one,Int.cast_sub,hAdd] using hm
  have hEq := integer_horizontal_reduce_unique (1:ℝ) (x.re+(n:ℝ)) (by norm_num)
    (m-n) (by simpa only [abs_one] using hn') hShift
  exact Subtype.ext (congrArg (fun k : ℤ => g^k) (sub_eq_zero.mp hEq))

/-- The whole physical width-one quotient, for every angular and radial
measurable profile, has exact fixed area `da dθ` on the positive side. -/
theorem actual_original_unit_cusp_fixed_period_area (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ] :
    let H := Subgroup.zpowers g
    let q (p : ℝ × ℝ) := OrbitSurface.projection H
      (P • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩)
    MeasurePreserving q fixedPositiveCuspPeriodArea (OrbitSurface.area H) := by
  let H := Subgroup.zpowers g
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let D := (fun z : ℍ => P • z) '' S
  let Q (p : ℝ × ℝ) := UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩
  let π := OrbitSurface.projection H
  have hQm : Measurable Q :=
    WP.V5.Spectral.FilledWeightArea.original_ofComplex_measurable.comp
      (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (measurable_snd.prodMk measurable_fst.inv))
  have hInv (z : ℍ) : Q (cuspAreaAngle z) = z := by
    change UpperHalfPlane.ofComplex ⟨z.re,(z.im⁻¹)⁻¹⟩ = z
    rw [inv_inv]
    exact UpperHalfPlane.ofComplex_apply z
  have hQ : MeasurePreserving Q fixedPositiveCuspPeriodArea (volume.restrict S) := by
    refine ⟨hQm,?_⟩
    rw [← cusp_period_angle_measurePreserving.map_eq,
      Measure.map_map hQm cusp_area_angle_embedding.measurable,
      show Q ∘ cuspAreaAngle = id from funext hInv,Measure.map_id]
  have hP : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hM : MeasurePreserving (fun z : ℍ => P • z) (volume.restrict S) (volume.restrict D) := by
    let e := (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding
    have h := e.restrict_map (volume : Measure ℍ) D
    change (Measure.map (fun z : ℍ => P • z) volume).restrict D =
      Measure.map (fun z : ℍ => P • z)
        (volume.restrict ((fun z : ℍ => P • z) ⁻¹' D)) at h
    rw [hP.map_eq,show (fun z : ℍ => P • z) ⁻¹' D = S from preimage_image_eq _ e.injective] at h
    exact ⟨e.measurable,h.symm⟩
  have hQuot : MeasurePreserving π (volume.restrict D) (OrbitSurface.area H) :=
    ⟨OrbitSurface.measurable_projection H,(OrbitSurface.area_eq_map_restrict H
      (original_unit_cusp_period_isFundamentalDomain g P hForm)).symm⟩
  exact hQuot.comp (hM.comp hQ)

end WP.V5.Spectral.SchulzeExact
