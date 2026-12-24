import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.Exhaustion
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.NormalizedEstimate
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Density
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Frame

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CylinderAreaEstimate
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CylinderArea
open WP.V5.Stage1.PeriodicPartition WP.V5.Stage1.CuspCoordinate
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- Exact density-scaled divergence, including outside H where the genuine
compact test and its derivative are zero. -/
theorem intrinsic_eq_scaled_divergence (L R:ℝ) (hL:0<L) (hR:0<R) (w:ℂ):
    cylinderTest L R w+w.im^2*fderiv ℝ (cylinderTest L R) w (waistField w)=
      w.im^2*((fderiv ℝ (cylinderField L R) w 1).re+
        (fderiv ℝ (cylinderField L R) w Complex.I).im):=by
  by_cases hw:0<w.im
  · rw [cylinderField_divergence L R hL hR w hw]
    field_simp
  · have hn:w∉tsupport (cylinderTest L R):=fun hm=>hw (cylinderTest_tsupport_positive L R hL hR hm)
    have hnf:w∉tsupport (cylinderField L R):=fun hm=>hn ((closure_mono (cylinderField_support_subset L R)) hm)
    rw [image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn,
      fderiv_of_notMem_tsupport ℝ hnf]
    simp

theorem intrinsic_cylinder_divergence_continuous (L R:ℝ) (hL:0<L) (hR:0<R):
    Continuous (fun w:ℂ=>cylinderTest L R w+w.im^2*
      fderiv ℝ (cylinderTest L R) w (waistField w)):=by
  have hd:Continuous (fderiv ℝ (cylinderField L R)):=
    (cylinderField_contDiff L R hL hR).continuous_fderiv (by simp)
  have hh:Continuous (fun w:ℂ=>w.im^2*((fderiv ℝ (cylinderField L R) w 1).re+
      (fderiv ℝ (cylinderField L R) w Complex.I).im)):=
    (Complex.continuous_im.pow 2).mul
      ((Complex.continuous_re.comp (hd.clm_apply continuous_const)).add
        (Complex.continuous_im.comp (hd.clm_apply continuous_const)))
  simpa only [←intrinsic_eq_scaled_divergence L R hL hR] using hh

/-- The unique Foundation exact density dictionary transfers this SAME
intrinsic divergence to the actual Euclidean GG integral. -/
theorem cylinder_coordinate_integral (L R:ℝ) (hL:0<L) (hR:0<R) (S:Set ℍ) (hS:MeasurableSet S):
    (∫z in S,cylinderTest L R z+z.im^2*fderiv ℝ (cylinderTest L R) z (waistField z))=
      ∫w in UpperHalfPlane.coe '' S,(fderiv ℝ (cylinderField L R) w 1).re+
        (fderiv ℝ (cylinderField L R) w Complex.I).im:=by
  have h:=coordinate_area_integral S hS _ (intrinsic_cylinder_divergence_continuous L R hL hR).measurable
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS)] with w hw
  obtain ⟨z,_hz,rfl⟩:=hw
  rw [intrinsic_eq_scaled_divergence L R hL hR]
  change (1/z.im^2)*(z.im^2*_)=_
  field_simp

/-- Original SL frame preserves actual H2 area; no arbitrary model
homeomorphism or full cyclic quotient finite area is involved. -/
theorem frame_intrinsic_cylinder_integral
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W:Set ℍ) (L R:ℝ):
    (∫z in (fun v:ℍ=>conjugator g hg • v) ⁻¹' W,
      cylinderTest L R z+z.im^2*fderiv ℝ (cylinderTest L R) z (waistField z))=
      ∫z in W,cylinderTest L R (normalizedPoint g hg z)+(normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest L R) (normalizedPoint g hg z) (waistField (normalizedPoint g hg z)):=by
  let P:=conjugator g hg
  have hm:=(frame_area_preserving P).restrict_preimage_emb (Homeomorph.smul P).measurableEmbedding W
  have h:=hm.integral_comp (Homeomorph.smul P).measurableEmbedding
    (fun z:ℍ=>cylinderTest L R (normalizedPoint g hg z)+(normalizedPoint g hg z).im^2*
      fderiv ℝ (cylinderTest L R) (normalizedPoint g hg z) (waistField (normalizedPoint g hg z)))
  simpa only [normalizedPoint,P,inv_smul_smul] using h

/-- Exact H1 transfer for arbitrary actual graph portion T. -/
theorem frame_cylinder_graph_partition
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (T:Set ℍ):
    (∫⁻z in (fun v:ℍ=>conjugator g hg • v) ⁻¹' T,
      ENNReal.ofReal (periodWeight (translationLength g) (waistTime z))
      ∂(Measure.hausdorffMeasure 1:Measure ℍ))=
      ∫⁻z in T,cylinderWeight g hg z ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  let P:=conjugator g hg
  have hm:=(IsometryEquiv.constSMul (X:=ℍ) P).measurePreserving_hausdorffMeasure 1
  have h:=hm.setLIntegral_comp_preimage_emb (Homeomorph.smul P).measurableEmbedding (cylinderWeight g hg) T
  change (∫⁻z in (fun v:ℍ=>P • v) ⁻¹' T,cylinderWeight g hg (P • z)
    ∂(Measure.hausdorffMeasure 1:Measure ℍ))=_ at h
  simpa only [cylinderWeight,normalizedPoint,P,inv_smul_smul] using h

/-- The REAL framed compact divergence is bounded solely by its counted
weighted graph portion. Actual waist-zero is supplied pointwise, never as
a zero-measure cuff hypothesis. -/
theorem framed_cylinder_divergence_le_graph
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W T:Set ℍ)
    (hW:MeasurableSet W) (hT:MeasurableSet T) (hTW:T⊆frontier W)
    (hzero:∀w∈frontier W,w∉T→(normalizedPoint g hg w).re=0)
    (hlocal:∀K:Set ℍ,IsCompact K→(Measure.hausdorffMeasure 1:Measure ℍ) (frontier W∩K)<⊤)
    (R:ℝ) (hR:0<R):
    ENNReal.ofReal |∫z in W,cylinderTest (translationLength g) R (normalizedPoint g hg z)+
      (normalizedPoint g hg z).im^2*fderiv ℝ (cylinderTest (translationLength g) R)
        (normalizedPoint g hg z) (waistField (normalizedPoint g hg z))|≤
      ∫⁻z in T,cylinderWeight g hg z ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  let P:=conjugator g hg
  let S:Set ℍ:=(fun v:ℍ=>P • v) ⁻¹' W
  let Tn:Set ℍ:=(fun v:ℍ=>P • v) ⁻¹' T
  have hS:MeasurableSet S:=(Homeomorph.smul P).measurable hW
  have hTn:MeasurableSet Tn:=(Homeomorph.smul P).measurable hT
  have hfront:(fun v:ℍ=>P • v) ⁻¹' frontier W=frontier S:=(Homeomorph.smul P).preimage_frontier W
  have hTS:Tn⊆frontier S:=by
    intro v hv
    rw [←hfront]
    exact hTW hv
  have hz:∀v∈frontier S,v∉Tn→v.re=0:=by
    intro v hv hn
    have hh: P • v∈frontier W:=by change v∈(fun v:ℍ=>P • v) ⁻¹' frontier W; rwa [hfront]
    have he:=hzero (P • v) hh hn
    simpa only [normalizedPoint,P,inv_smul_smul] using he
  have hb:=normalized_cylinder_divergence_le_graph (translationLength g) R
    (translationLength_pos g hg) hR S Tn hS hTn hTS hz
    (fun K hK hp=>(frame_coordinate_frontier_local_finite P W hlocal K hK hp).ne)
  rw [←frame_intrinsic_cylinder_integral g hg W (translationLength g) R,
    cylinder_coordinate_integral _ R (translationLength_pos g hg) hR S hS]
  rw [←frame_cylinder_graph_partition g hg T]
  exact hb

end WP.V5.Stage1.CylinderAreaEstimate
