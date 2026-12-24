import Papers.WP.Proof.Geometry.ActualCylinderCompact.CompactGG
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualEuclidean

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CylinderArea
open WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CylinderCalibration
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition WP.V5.Stage1.HyperbolicH1

/-- Actual calibrated norm bounded by the period weight divided by height. -/
theorem cylinderField_norm_le_weight (L R:ℝ) (w:ℂ) (hw:0<w.im):
    ‖cylinderField L R w‖≤periodWeight L (waistTime w)/w.im:=by
  have hp:=periodWeight_bounds L (waistTime w)
  have hk:=radialCutoff_bounds (waistRadius w/R)
  have hchi:0≤cylinderTest L R w:=(cylinderTest_bounds L R w).1
  have hcle:cylinderTest L R w≤periodWeight L (waistTime w):=by
    change (if 0<w.im then periodWeight L (waistTime w)*radialCutoff (waistRadius w/R) else 0)≤_
    rw [ite_eq_left hw]
    nlinarith
  rw [cylinderField,norm_smul,Real.norm_eq_abs,abs_of_nonneg hchi]
  calc
    _≤cylinderTest L R w*(1/w.im):=mul_le_mul_of_nonneg_left
      (waistField_norm_le_reciprocal_height w hw) hchi
    _≤periodWeight L (waistTime w)*(1/w.im):=mul_le_mul_of_nonneg_right hcle (by positivity)
    _=_:=by ring

/-- Exact weighted graph-portion H1 bound. ALL other frontier points must
be actual normalized waist points; this is later discharged by the actual
component/axis proof, never introduced as a source field. -/
theorem normalized_cylinder_boundary_lintegral_le_graph
    (L R:ℝ) (S T:Set ℍ) (hT:MeasurableSet T) (hTS:T⊆frontier S)
    (hzero:∀z∈frontier S,z∉T→z.re=0):
    (∫⁻w in frontier (UpperHalfPlane.coe '' S),ENNReal.ofReal ‖cylinderField L R w‖
      ∂(Measure.hausdorffMeasure 1:Measure ℂ))≤
      ∫⁻z in T,ENNReal.ofReal (periodWeight L (waistTime z))
        ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  have hpre:UpperHalfPlane.coe ⁻¹' frontier (UpperHalfPlane.coe '' S)=frontier S:=by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      UpperHalfPlane.continuous_coe,preimage_image_eq _ UpperHalfPlane.coe_injective]
  have hTm:MeasurableSet (UpperHalfPlane.coe '' T):=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hT
  have hTf:UpperHalfPlane.coe '' T⊆frontier (UpperHalfPlane.coe '' S):=by
    rintro w ⟨z,hz,rfl⟩
    change z∈UpperHalfPlane.coe ⁻¹' frontier (UpperHalfPlane.coe '' S)
    rw [hpre]
    exact hTS hz
  let f:ℂ → ℝ≥0∞:=fun w=>ENNReal.ofReal (periodWeight L (waistTime w))*ENNReal.ofReal (1/w.im)
  have hb:∀w∈frontier (UpperHalfPlane.coe '' S),
      ENNReal.ofReal ‖cylinderField L R w‖≤(UpperHalfPlane.coe '' T).indicator f w:=by
    intro w hw
    by_cases ht:w∈UpperHalfPlane.coe '' T
    · rw [indicator_of_mem ht]
      obtain ⟨z,_hz,rfl⟩:=ht
      change ENNReal.ofReal ‖cylinderField L R (z:ℂ)‖≤
        ENNReal.ofReal (periodWeight L (waistTime (z:ℂ)))*ENNReal.ofReal (1/(z:ℂ).im)
      have he:ENNReal.ofReal (periodWeight L (waistTime (z:ℂ))/(z:ℂ).im)=
          ENNReal.ofReal (periodWeight L (waistTime (z:ℂ)))*ENNReal.ofReal (1/(z:ℂ).im):=by
        rw [div_eq_mul_inv,←one_div,ENNReal.ofReal_mul (periodWeight_bounds _ _).1]
      exact (ENNReal.ofReal_le_ofReal (cylinderField_norm_le_weight L R z z.im_pos)).trans_eq he
    · rw [indicator_of_notMem ht]
      by_cases hy:0<w.im
      · let z:ℍ:=⟨w,hy⟩
        have hz:z∈frontier S:=by rw [←hpre];exact hw
        have hn:z∉T:=fun hh=>ht ⟨z,hh,rfl⟩
        have hx:w.re=0:=hzero z hz hn
        simp only [cylinderField_zero_on_waist L R w hx,norm_zero,ENNReal.ofReal_zero,le_refl]
      · simp [cylinderField,cylinderTest,waistCutoff,hy]
  calc
    _≤∫⁻w in frontier (UpperHalfPlane.coe '' S),(UpperHalfPlane.coe '' T).indicator f w
        ∂(Measure.hausdorffMeasure 1:Measure ℂ):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
      exact hb w hw
    _=∫⁻w in UpperHalfPlane.coe '' T,f w ∂(Measure.hausdorffMeasure 1:Measure ℂ):=by
      rw [setLIntegral_indicator hTm,inter_eq_left.mpr hTf]
    _≤_:=weighted_euclidean_lintegral_le_hyperbolic T hT _ (by
      apply ENNReal.continuous_ofReal.measurable.comp
      exact (periodWeight_contDiff L).continuous.measurable.comp (by
        unfold waistTime radiusSq
        fun_prop))

/-- Relative compact GG: the physical waist term is zero POINTWISE;
only the genuine graph-boundary portion remains, with coefficient ONE. -/
theorem normalized_cylinder_divergence_le_graph
    (L R:ℝ) (hL:0<L) (hR:0<R) (S T:Set ℍ) (hS:MeasurableSet S)
    (hT:MeasurableSet T) (hTS:T⊆frontier S)
    (hzero:∀z∈frontier S,z∉T→z.re=0)
    (hfront:∀K:Set ℂ,IsCompact K→K⊆{w:ℂ|0<w.im}→
      (Measure.hausdorffMeasure 1:Measure ℂ) (frontier (UpperHalfPlane.coe '' S)∩K)≠⊤):
    ENNReal.ofReal |∫w in UpperHalfPlane.coe '' S,(fderiv ℝ (cylinderField L R) w 1).re+
      (fderiv ℝ (cylinderField L R) w Complex.I).im|≤
      ∫⁻z in T,ENNReal.ofReal (periodWeight L (waistTime z))
        ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  obtain ⟨_hd,hi,hgg⟩:=actual_cylinder_compact_GG L R hL hR (UpperHalfPlane.coe '' S)
    (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS) hfront
  refine (ENNReal.ofReal_le_ofReal hgg).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _=>norm_nonneg _))]
  exact normalized_cylinder_boundary_lintegral_le_graph L R S T hT hTS hzero

end WP.V5.Stage1.CylinderArea
