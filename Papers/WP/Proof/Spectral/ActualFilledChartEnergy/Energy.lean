import Papers.WP.Proof.Geometry.ActualFilledLocalH1.Components

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledChartControl
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma actual_density_measurable (f:FilledPoint C.lift.group→ℂ):
 Measurable (actualFilledDensity C f):=by
 have h:=((filledComponent_measurable C f 1).norm.pow_const 2).add
   ((filledComponent_measurable C f Complex.I).norm.pow_const 2)
 convert h using 1
 funext p
 exact (filled_component_energy C f p).symm

/-- On the SAME actual source, the Dirichlet integral in ANY complete
preferred chart is bounded by the original global energy, with factor1.
This controls the derivative approximants without a new geometry field. -/
theorem actual_chart_dirichlet_le_original
 (f:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (i:ℕ):
 (∫⁻z in ((actualAtlas C).chart i).target,
   ENNReal.ofReal (euclideanEnergy
     (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z))≤
   ∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
     ∂OrbitSurface.area C.lift.group:=by
 let A:=actualAtlas C
 let w:=actualWeight C
 let U:=(A.chart i).target
 let mu:=filledModifiedMeasure C
 let D:FilledPoint C.lift.group→ℝ≥0∞:=fun p=>ENNReal.ofReal (actualFilledDensity C (extendFunction C f) p)
 have hD:Measurable D:=(actual_density_measurable C _).ennreal_ofReal
 have hinv:AEMeasurable (A.chart i).symm ((coordinateArea w i).restrict U):=
   (A.chart i).continuousOn_symm.aemeasurable (A.chart i).open_target.measurableSet
 have hmap:Measure.map (A.chart i).symm ((coordinateArea w i).restrict U)=
   mu.restrict (A.chart i).source:=actual_chart_area_map C i
 have he:∀ᵐp ∂mu, p∈(A.chart i).source→
   D p=ENNReal.ofReal
     (euclideanEnergy (fun z:ℂ=>extendFunction C f ((A.chart i).symm z)) ((A.chart i) p)/
       w.weight i ((A.chart i) p)):=by
   rw [show mu=Measure.map (oldPoint C.lift.group) (modifiedOldMeasure C) from rfl]
   apply (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff.mpr
   exact Eventually.of_forall fun q hq=>by
     apply congrArg ENNReal.ofReal
     rw [actual_filled_density_old C f hf q]
     exact (actual_any_chart_density C f hf (chartBase C i) q hq).symm
 have he':∀ᵐp ∂mu.restrict (A.chart i).source,
   D p=ENNReal.ofReal
     (euclideanEnergy (fun z:ℂ=>extendFunction C f ((A.chart i).symm z)) ((A.chart i) p)/
       w.weight i ((A.chart i) p)):=by
   filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (A.chart i).open_source.measurableSet] with p hp hmem
   exact hp hmem
 have hcoord:=ae_of_ae_map hinv (by rwa [hmap])
 have hcoord':∀ᵐz ∂(coordinateArea w i).restrict U,
   D ((A.chart i).symm z)=ENNReal.ofReal
     (euclideanEnergy (fun y:ℂ=>extendFunction C f ((A.chart i).symm y)) z/w.weight i z):=by
   filter_upwards [hcoord,ae_restrict_mem (A.chart i).open_target.measurableSet] with z hz hzt
   simpa only [(A.chart i).right_inv hzt] using hz
 have hint:(∫⁻z,D ((A.chart i).symm z) ∂(coordinateArea w i).restrict U)=
   ∫⁻p,D p ∂mu.restrict (A.chart i).source:=by
   rw [←hmap,lintegral_map' hD.aemeasurable hinv]
 have hlocal:(∫⁻z,D ((A.chart i).symm z) ∂(coordinateArea w i).restrict U)=
   ∫⁻z in U,ENNReal.ofReal
     (euclideanEnergy (fun y:ℂ=>extendFunction C f ((A.chart i).symm y)) z):=by
   rw [lintegral_congr_ae hcoord',coordinateArea,restrict_withDensity (A.chart i).open_target.measurableSet]
   rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
     ((w.continuous i).aemeasurable (A.chart i).open_target.measurableSet).ennreal_ofReal
     (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
   apply lintegral_congr_ae
   filter_upwards [ae_restrict_mem (A.chart i).open_target.measurableSet] with z hz
   simp only [Pi.mul_apply]
   rw [ENNReal.ofReal_div_of_pos (w.positive i z hz)]
   exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (w.positive i z hz)).ne' ENNReal.ofReal_ne_top
 calc
  _ = ∫⁻p,D p ∂mu.restrict (A.chart i).source:=hlocal.symm.trans hint
  _ ≤ ∫⁻p,D p ∂mu:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
  _ = _:=by
    change (∫⁻p,ENNReal.ofReal (actualFilledDensity C (extendFunction C f) p)
      ∂filledModifiedMeasure C)=_
    rw [←actual_weight_area_eq_modified_measure C]
    exact actual_filled_dirichlet_energy C f hf

/-- BOTH actual coordinate derivative fields on the FULL original chart
target are genuinely L2. Finite global original energy supplies this;
there is no locally bounded-energy input or filling-H1 field. -/
theorem actual_chart_derivatives_memLp
 (f:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
   ∂OrbitSurface.area C.lift.group)<⊤)(i:ℕ):
 let F:=fun z:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm z)
 MemLp (fun z=>fderiv ℝ F z 1) 2 (volume.restrict ((actualAtlas C).chart i).target) ∧
 MemLp (fun z=>fderiv ℝ F z Complex.I) 2 (volume.restrict ((actualAtlas C).chart i).target):=by
 let F:=fun z:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm z)
 have hfin:(∫⁻z in ((actualAtlas C).chart i).target,
   ENNReal.ofReal (euclideanEnergy F z))<⊤:=
   lt_of_le_of_lt (actual_chart_dirichlet_le_original C f hf i) hE
 have hm (v:ℂ):AEStronglyMeasurable (fun z=>fderiv ℝ F z v)
   (volume.restrict ((actualAtlas C).chart i).target):=
   (measurable_fderiv_apply_const ℝ F v).aestronglyMeasurable
 have hbound (v:ℂ)(hv:∀z,‖fderiv ℝ F z v‖^2≤euclideanEnergy F z):
   MemLp (fun z=>fderiv ℝ F z v) 2 (volume.restrict ((actualAtlas C).chart i).target):=by
   apply (memLp_two_iff_integrable_sq_norm (hm v)).mpr
   refine ⟨(hm v).norm.pow 2,?_⟩
   apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).mpr
   exact lt_of_le_of_lt (lintegral_mono fun z=>ENNReal.ofReal_le_ofReal (hv z)) hfin
 constructor
 · exact hbound 1 (fun z=>le_add_of_nonneg_right (sq_nonneg _))
 · exact hbound Complex.I (fun z=>le_add_of_nonneg_left (sq_nonneg _))

end WP.V5.Spectral.FilledChartControl
