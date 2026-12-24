import Papers.WP.Proof.Geometry.ActualFilledWeightArea.CenterParameter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

def stockPhysicalQ (c : ℂ) (p : ℝ×ℝ) : ℂ := stockQ c (Complex.measurableEquivRealProd.symm p)

def stockParameterMeasure : Measure (ℝ×ℝ) :=
  ((volume : Measure (ℝ×ℝ)).withDensity (fun p =>
    ENNReal.ofReal ((CuspDisk.density capCircumference p.2)^2))).restrict
    (parameterStrip fillCut (uniformHeight normInnerCut))

lemma stockPhysicalQ_measurable (c : ℂ) : Measurable (stockPhysicalQ c) :=
  (show Differentiable ℂ (stockQ c) from fun z => (stockQ_hasDerivAt c z).differentiableAt).continuous.measurable.comp
    Complex.measurableEquivRealProd.symm.measurable

lemma stock_parameter_map_eq (c : ℂ) (hc : ‖c‖=1) :
    Measure.map (stockPhysicalQ c) stockParameterMeasure =
      ((volume : Measure ℂ).withDensity (fun w => ENNReal.ofReal (centerWeight w))).restrict
        {w:ℂ|‖w‖<fillRadius} := by
  let μ := (volume : Measure ℂ).withDensity (fun w => ENNReal.ofReal (centerWeight w))
  let S := parameterStrip fillCut (uniformHeight normInnerCut)
  have hS : MeasurableSet S := parameterStrip_measurable _ _
  have hmap : Measure.map (stockPhysicalQ c) stockParameterMeasure =
      μ.restrict {w:ℂ|w≠0 ∧ ‖w‖<fillRadius} := by
    ext t ht
    rw [Measure.map_apply (stockPhysicalQ_measurable c) ht,stockParameterMeasure,
      Measure.restrict_apply ((stockPhysicalQ_measurable c) ht),
      withDensity_apply _ (((stockPhysicalQ_measurable c) ht).inter hS),Measure.restrict_apply ht]
    change (∫⁻p in stockPhysicalQ c ⁻¹' t ∩ S,_) =
      ((volume : Measure ℂ).withDensity (fun w => ENNReal.ofReal (centerWeight w)))
        (t ∩ {w:ℂ|w≠0 ∧ ‖w‖<fillRadius})
    have hP : MeasurableSet {w:ℂ|w≠0 ∧ ‖w‖<fillRadius} :=
      (measurableSet_singleton (0:ℂ)).compl.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    rw [withDensity_apply _ (ht.inter hP)]
    have h := stockQ_lintegral_image c hc
      (((stockPhysicalQ_measurable c) ht).inter hS)
      (fun p hp => hp.2.1) (fun _ => 1)
    simp only [mul_one] at h
    have him : stockPhysicalQ c '' (stockPhysicalQ c ⁻¹' t ∩ S) =
        t ∩ {w:ℂ|w≠0 ∧ ‖w‖<fillRadius} := by
      rw [inter_comm,image_inter_preimage]
      have hm : stockPhysicalQ c '' S = {w:ℂ|w≠0 ∧ ‖w‖<fillRadius} := stockQ_image_parameterStrip c hc
      rw [hm,inter_comm]
    change (∫⁻p in stockPhysicalQ c ⁻¹' t ∩ S,_) = _
    change (∫⁻w in stockPhysicalQ c '' (stockPhysicalQ c ⁻¹' t ∩ S),_) = _ at h
    rw [him] at h
    exact h.symm
  rw [hmap]
  apply Measure.restrict_congr_set
  have hz : ∀ᵐ w:ℂ ∂μ,w≠0 := by rw [ae_iff];simp
  filter_upwards [hz] with w hw
  exact propext ⟨And.right,fun h => ⟨hw,h⟩⟩

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

lemma stock_parameter_weighted_measure (j : Fin C.atlas.count) :
    stockParameterMeasure =
      ((parameterArea (uniformHeight normInnerCut)).restrict
        (parameterStrip fillCut (uniformHeight normInnerCut))).withDensity
        (fun p => ENNReal.ofReal (oldModifiedFactor C
          (projectedPhysical C j (uniformHeight normInnerCut) p))) := by
  let Y := uniformHeight normInnerCut
  let S := parameterStrip fillCut Y
  have hS : MeasurableSet S := parameterStrip_measurable _ _
  have hw : Measurable (fun p => ENNReal.ofReal (oldModifiedFactor C
      (projectedPhysical C j Y p))) :=
    ((oldModifiedFactor_smooth C).continuous.measurable.comp (projectedPhysical_measurable C j Y)).ennreal_ofReal
  rw [stockParameterMeasure,parameterArea,restrict_withDensity hS,restrict_withDensity hS,
    ←withDensity_mul _ (by fun_prop) hw]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  have hy : uniformHeight (1/4:ℝ)<Y+p.2 := stock_height_gt_quarter.trans hp.2
  have hpos : 0<Y+p.2 := (uniform_height_pos (1/4:ℝ) (by norm_num)).trans hy
  change ENNReal.ofReal ((CuspDisk.density capCircumference p.2)^2) =
    ENNReal.ofReal (1/(Y+p.2)^2)*ENNReal.ofReal (oldModifiedFactor C
      (projectedPhysical C j Y (p.1,p.2)))
  rw [oldModifiedFactor_physical_point C j p.1 p.2 hy,←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  field_simp [hpos.ne']
  rfl

lemma stock_filled_parameter_map (j : Fin C.atlas.count) :
    Measure.map (oldPoint C.lift.group ∘ projectedPhysical C j (uniformHeight normInnerCut))
      stockParameterMeasure =
      (filledModifiedMeasure C).restrict
        (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
  let f := projectedPhysical C j (uniformHeight normInnerCut)
  let w : OrbitSurface C.lift.group → ℝ≥0∞ := fun q => ENNReal.ofReal (oldModifiedFactor C q)
  have hf : Measurable f := projectedPhysical_measurable C j _
  have ho := (continuous_oldPoint C.lift.group).measurable
  have hw : Measurable w := (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
  have hpre : oldPoint C.lift.group ⁻¹'
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source =
      cuspRegion C.lift.group fillCut (C.atlas.generator j) := by
    ext q
    rw [mem_preimage,oldPoint_mem_center_source_iff,range_classDiskMap,sourceCuspEquiv_region]
  rw [←Measure.map_map ho hf,stock_parameter_weighted_measure C j]
  change Measure.map (oldPoint C.lift.group) (Measure.map f
    (((parameterArea (uniformHeight normInnerCut)).restrict
      (parameterStrip fillCut (uniformHeight normInnerCut))).withDensity (w ∘ f))) = _
  rw [map_density_comp _ f hf w hw,
    (physical_cusp_measurePreserving C j fillCut fillCut_pos (by norm_num [fillCut]) _).map_eq,
    ←restrict_withDensity (isOpen_cuspRegion C.lift.group fillCut (C.atlas.generator j)).measurableSet,
    ←modified_old_measure_eq_smooth_density C,filledModifiedMeasure,
    Measure.restrict_map ho (centerFilledChart C.lift.group (sourceCuspEquiv C j)).open_source.measurableSet,hpre]

/-- Exact area in the ENTIRE original stock center chart, derived through
its actual physical points and Jacobian; the filled point has zero mass. -/
theorem original_center_filled_chart_map (j : Fin C.atlas.count) :
    Measure.map (centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (centerWeight z))).restrict
        (centerFilledChart C.lift.group (sourceCuspEquiv C j)).target) =
      (filledModifiedMeasure C).restrict
        (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
  obtain ⟨c,hc,hgraph⟩ := actual_full_stock_center_weight C j
  have htarget : (centerFilledChart C.lift.group (sourceCuspEquiv C j)).target =
      {w:ℂ|‖w‖<fillRadius} := centerFilledChart_target _ _
  have ha : AEMeasurable (centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (centerWeight z))).restrict
        {w:ℂ|‖w‖<fillRadius}) :=
    (by
      rw [←htarget]
      exact (centerFilledChart C.lift.group (sourceCuspEquiv C j)).continuousOn_symm.aemeasurable
        ((centerFilledChart C.lift.group (sourceCuspEquiv C j)).open_target.measurableSet))
  rw [htarget,←stock_parameter_map_eq c hc,
    AEMeasurable.map_map_of_aemeasurable (by rw [stock_parameter_map_eq c hc];exact ha)
      (stockPhysicalQ_measurable c).aemeasurable]
  have heq : ((centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm ∘ stockPhysicalQ c) =ᵐ[stockParameterMeasure]
      oldPoint C.lift.group ∘ projectedPhysical C j (uniformHeight normInnerCut) := by
    filter_upwards [ae_restrict_mem (parameterStrip_measurable fillCut (uniformHeight normInnerCut))] with p hp
    obtain ⟨v,hv,hpoint,_hweight⟩ := hgraph p.1 p.2 hp.2
    change (centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm
      ((capRadius:ℂ)*expPhysical p*c) = _
    rw [←hv,←centerFilledChart_on_disk C.lift.group (sourceCuspEquiv C j) v,
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).left_inv
        (by rw [centerFilledChart_source];exact mem_range_self v)]
    exact hpoint.symm
  rw [Measure.map_congr heq,stock_filled_parameter_map C j]
end WP.V5.Spectral.FilledWeightArea
