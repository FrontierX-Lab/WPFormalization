import Papers.WP.Proof.Geometry.ActualFilledLinearH1.DerivativeMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLinearH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1 WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

lemma original_old_chart_coordinate_nonzero (p:FilledPoint C.lift.group)
    (q:OrbitSurface C.lift.group) (hq:oldPoint C.lift.group q∈(chartAt ℂ p).source) :
    (chartAt ℂ p) (oldPoint C.lift.group q)≠0 := by
  cases p with
  | inl r =>
    change oldPoint C.lift.group q∈(oldFilledChart C.lift.group r).source at hq
    change oldFilledChart C.lift.group r (oldPoint C.lift.group q)≠0
    rw [oldFilledChart_oldPoint]
    have hi:=oldChart_target_im C.lift.group r _
      ((chartAt ℂ r).map_source ((oldPoint_mem_oldChart_source C.lift.group r q).mp hq))
    intro h
    rw [h] at hi
    exact (lt_irrefl (0:ℝ)) hi
  | inr c =>
    change oldPoint C.lift.group q∈(centerFilledChart C.lift.group c).source at hq
    change centerFilledChart C.lift.group c (oldPoint C.lift.group q)≠0
    obtain ⟨w,hw⟩:=(oldPoint_mem_center_source_iff C.lift.group c q).mp hq
    rw [←hw,centerFilledChart_oldF]
    exact w.property.1

def maskedFamily (f:OrbitSurface C.lift.group→ℂ) (d:Plane) (i:ℕ) : Plane→ℝ :=
  maskedDerivative C (chartBase C i) f d

/-- At every old point the fixed mask leaves the actual first-chart
component UNCHANGED. This is the genuine same-point geometric diagram. -/
lemma masked_component_at_old (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ) (d:Plane) (q:OrbitSurface C.lift.group) :
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (maskedFamily C f d) (oldPoint C.lift.group q)=
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (fun i v=>(fderiv ℝ (preferredFunction C (chartBase C i) f) v d).re) (oldPoint C.lift.group q) := by
  let i:=chartIndex (actualAtlas C) (oldPoint C.lift.group q)
  let z:ℂ:=((actualAtlas C).chart i) (oldPoint C.lift.group q)
  have hi:oldPoint C.lift.group q∈(chartAt ℂ (chartBase C i)).source:=chartIndex_mem (actualAtlas C) _
  have hz:z≠0:=original_old_chart_coordinate_nonzero C _ q hi
  have hv:Complex.measurableEquivRealProd z∈preferredDomain C (chartBase C i) ∧
      Complex.measurableEquivRealProd z≠0 := by
    constructor
    · change Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z)∈(chartAt ℂ (chartBase C i)).target
      rw [Complex.measurableEquivRealProd.symm_apply_apply]
      exact (chartAt ℂ (chartBase C i)).map_source hi
    · intro h
      apply hz
      apply Complex.measurableEquivRealProd.injective
      exact h
  change maskedDerivative C (chartBase C i) f d (Complex.measurableEquivRealProd z)/
      Real.sqrt (pointWeight (actualWeight C) (oldPoint C.lift.group q))=
    (fderiv ℝ (preferredFunction C (chartBase C i) f) (Complex.measurableEquivRealProd z) d).re/
      Real.sqrt (pointWeight (actualWeight C) (oldPoint C.lift.group q))
  rw [maskedDerivative,ite_eq_left hv]

/-- Every filled center has zero actual modified mass, by the original
oldPoint map. No pointwise equality at a nonsmooth center is asserted. -/
theorem masked_component_eq_ae (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ) (d:Plane) :
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (maskedFamily C f d) =ᵐ[(sourcePointed C root).measure]
      weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization
        (fun i v=>(fderiv ℝ (preferredFunction C (chartBase C i) f) v d).re) := by
  change _ =ᵐ[areaMeasure (actualWeight C)] _
  rw [actual_weight_area_eq_modified_measure C,filledModifiedMeasure]
  apply (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff.mpr
  exact Filter.Eventually.of_forall (masked_component_at_old C root f d)

/-- Fixed masks preserve the SAME real weak-H1 relation and mass/gradient
integrability. Hence derivativeMap can be used as a literally LINEAR
representative, rather than merely a family of nonlinear choices. -/
theorem masked_normal_h1 (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (fun p=>(extendFunction C f p).re) (maskedFamily C f (1,0)) (maskedFamily C f (0,1)) := by
  obtain ⟨hM,hX,hY,hLocal⟩:=actual_real_normal_h1 C root f hf hL2 hE
  refine ⟨hM,hX.ae_eq (masked_component_eq_ae C root f (1,0)).symm,
    hY.ae_eq (masked_component_eq_ae C root f (0,1)).symm,?_⟩
  intro i
  obtain ⟨hF,hx,hy,hW⟩:=hLocal i
  have hXA:=maskedDerivative_eq_ae C (chartBase C i) f (1,0)
  have hYA:=maskedDerivative_eq_ae C (chartBase C i) f (0,1)
  refine ⟨hF,?_,?_,?_⟩
  · intro K hK hKU
    exact (hx K hK hKU).ae_eq ((hXA.filter_mono (ae_mono (Measure.restrict_mono_set volume hKU))).symm)
  · intro K hK hKU
    exact (hy K hK hKU).ae_eq ((hYA.filter_mono (ae_mono (Measure.restrict_mono_set volume hKU))).symm)
  · apply weakGradientOn_congr_gradient_ae hW
    · filter_upwards [hXA] with v hv
      exact congrArg Complex.ofReal hv.symm
    · filter_upwards [hYA] with v hv
      exact congrArg Complex.ofReal hv.symm
end WP.V5.Spectral.FilledLinearH1
