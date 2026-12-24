import Papers.WP.Proof.Geometry.ActualFilledLocalH1.Whole
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction
import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLocalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.WeakLinear
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Actual local derivatives of the SAME original complex extension;
real and imaginary parts are taken only after differentiation. -/
def realChartX (f:OrbitSurface C.lift.group→ℂ) (i:ℕ) (p:Plane) : ℝ :=
  (fderiv ℝ (preferredFunction C (chartBase C i) f) p (1,0)).re

def realChartY (f:OrbitSurface C.lift.group→ℂ) (i:ℕ) (p:Plane) : ℝ :=
  (fderiv ℝ (preferredFunction C (chartBase C i) f) p (0,1)).re

lemma real_component_eq (root:FilledPoint C.lift.group) (f:OrbitSurface C.lift.group→ℂ)
    (p:FilledPoint C.lift.group) :
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (realChartX C f) p=
      (filledComponent C (extendFunction C f) 1 p).re ∧
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (realChartY C f) p=
      (filledComponent C (extendFunction C f) Complex.I p).re := by
  constructor
  · change (fderiv ℝ (preferredFunction C (chartBase C (chartIndex (actualAtlas C) p)) f)
      (Complex.measurableEquivRealProd (((actualAtlas C).chart (chartIndex (actualAtlas C) p)) p)) (1,0)).re /
      Real.sqrt (pointWeight (actualWeight C) p)=_
    rw [preferred_actual_derivative,Complex.measurableEquivRealProd.symm_apply_apply]
    exact (Complex.div_ofReal_re _ _).symm
  · change (fderiv ℝ (preferredFunction C (chartBase C (chartIndex (actualAtlas C) p)) f)
      (Complex.measurableEquivRealProd (((actualAtlas C).chart (chartIndex (actualAtlas C) p)) p)) (0,1)).re /
      Real.sqrt (pointWeight (actualWeight C) p)=_
    rw [preferred_actual_derivative,Complex.measurableEquivRealProd.symm_apply_apply]
    exact (Complex.div_ofReal_re _ _).symm

/-- TRUE membership in the SOLE existing normal weak-H1 definition.
The source normal metric/area are constructed internally; no compatibility,
weak-H1, gradient-energy or derivative-integrability field is supplied.
Computed normal objects carry the already approved generic metric prior. -/
theorem actual_real_normal_h1 (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (fun p=>(extendFunction C f p).re) (realChartX C f) (realChartY C f) := by
  obtain ⟨hM,hX,hY,hLocal⟩:=actual_filled_complex_h1_data C f hf hL2 hE
  refine ⟨hM.re,?_,?_,?_⟩
  · have he:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (realChartX C f)=
        fun p=>(filledComponent C (extendFunction C f) 1 p).re :=
      funext (fun p=>(real_component_eq C root f p).1)
    rw [he]
    exact hX.re
  · have he:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (realChartY C f)=
        fun p=>(filledComponent C (extendFunction C f) Complex.I p).re :=
      funext (fun p=>(real_component_eq C root f p).2)
    rw [he]
    exact hY.re
  · intro i
    obtain ⟨hF,hx,hy,hW⟩:=hLocal i
    refine ⟨fun K hK hKU=>(hF K hK hKU).re,
      fun K hK hKU=>(hx K hK hKU).re,fun K hK hKU=>(hy K hK hKU).re,?_⟩
    exact weak_real_part (preferredDomain_open C (chartBase C i)) hW
def imagChartX (f:OrbitSurface C.lift.group→ℂ) (i:ℕ) (p:Plane) : ℝ :=
  (fderiv ℝ (preferredFunction C (chartBase C i) f) p (1,0)).im

def imagChartY (f:OrbitSurface C.lift.group→ℂ) (i:ℕ) (p:Plane) : ℝ :=
  (fderiv ℝ (preferredFunction C (chartBase C i) f) p (0,1)).im

lemma imag_component_eq (root:FilledPoint C.lift.group) (f:OrbitSurface C.lift.group→ℂ)
    (p:FilledPoint C.lift.group) :
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (imagChartX C f) p=
      (filledComponent C (extendFunction C f) 1 p).im ∧
    weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (imagChartY C f) p=
      (filledComponent C (extendFunction C f) Complex.I p).im := by
  constructor
  · change (fderiv ℝ (preferredFunction C (chartBase C (chartIndex (actualAtlas C) p)) f)
      (Complex.measurableEquivRealProd (((actualAtlas C).chart (chartIndex (actualAtlas C) p)) p)) (1,0)).im /
      Real.sqrt (pointWeight (actualWeight C) p)=_
    rw [preferred_actual_derivative,Complex.measurableEquivRealProd.symm_apply_apply]
    exact (Complex.div_ofReal_im _ _).symm
  · change (fderiv ℝ (preferredFunction C (chartBase C (chartIndex (actualAtlas C) p)) f)
      (Complex.measurableEquivRealProd (((actualAtlas C).chart (chartIndex (actualAtlas C) p)) p)) (0,1)).im /
      Real.sqrt (pointWeight (actualWeight C) p)=_
    rw [preferred_actual_derivative,Complex.measurableEquivRealProd.symm_apply_apply]
    exact (Complex.div_ofReal_im _ _).symm

/-- TRUE membership in the SOLE existing normal weak-H1 definition.
The source normal metric/area are constructed internally; no compatibility,
weak-H1, gradient-energy or derivative-integrability field is supplied.
Computed normal objects carry the already approved generic metric prior. -/
theorem actual_imag_normal_h1 (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (fun p=>(extendFunction C f p).im) (imagChartX C f) (imagChartY C f) := by
  obtain ⟨hM,hX,hY,hLocal⟩:=actual_filled_complex_h1_data C f hf hL2 hE
  refine ⟨hM.im,?_,?_,?_⟩
  · have he:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (imagChartX C f)=
        fun p=>(filledComponent C (extendFunction C f) 1 p).im :=
      funext (fun p=>(imag_component_eq C root f p).1)
    rw [he]
    exact hX.im
  · have he:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (imagChartY C f)=
        fun p=>(filledComponent C (extendFunction C f) Complex.I p).im :=
      funext (fun p=>(imag_component_eq C root f p).2)
    rw [he]
    exact hY.im
  · intro i
    obtain ⟨hF,hx,hy,hW⟩:=hLocal i
    refine ⟨fun K hK hKU=>(hF K hK hKU).im,
      fun K hK hKU=>(hx K hK hKU).im,fun K hK hKU=>(hy K hK hKU).im,?_⟩
    exact weak_imag_part (preferredDomain_open C (chartBase C i)) hW
end WP.V5.Spectral.FilledLocalH1
