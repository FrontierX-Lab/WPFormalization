import Papers.WP.Proof.Geometry.ActualFilledFunctionCoordinates.PhysicalShift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspDiskFunction WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The actual original function in the ORIGINAL stock center chart.
The same sole extension takes its original zero value at the filled point. -/
def stockFunction (c:ParabolicCuspClass C.lift.group) (f:OrbitSurface C.lift.group→ℂ) (z:ℂ) : ℂ :=
  extendFunction C f ((centerFilledChart C.lift.group c).symm z)

lemma stockFunction_on_disk (c:ParabolicCuspClass C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ) (v:FillDisk) :
    stockFunction C c f v.val=extendFunction C f (centerChart C.lift.group c v) := by
  unfold stockFunction
  rw [←centerFilledChart_on_disk C.lift.group c v,
    (centerFilledChart C.lift.group c).left_inv
      (by rw [centerFilledChart_source];exact mem_range_self v)]

lemma stockFunction_center (c:ParabolicCuspClass C.lift.group) (f:OrbitSurface C.lift.group→ℂ) :
    stockFunction C c f 0=0 := by
  let v : FillDisk := ⟨0,by simpa only [norm_zero] using (show 0<fillRadius from cuspDiskRadius_pos fillCut)⟩
  change stockFunction C c f v.val=0
  rw [stockFunction_on_disk]
  have hc : centerChart C.lift.group c v=newPoint C.lift.group c := by simp [centerChart,v]
  rw [hc,extendFunction]
  exact Function.extend_apply' f (fun _=>0) (newPoint C.lift.group c) (by simp [oldPoint,newPoint])

/-- ONE genuine phase BEFORE ALL functions. The entire normalized open
unit disk, INCLUDING zero, represents exactly the SAME original stock
function. This is the actual full-stock coupling needed for weak-H1
transport; no arbitrary chart compatibility field is added. -/
theorem actual_stock_function_normalized (j:Fin C.atlas.count) :
    ∃c:ℂ,‖c‖=1 ∧ ∀(f:OrbitSurface C.lift.group→ℂ)(w:ℂ),‖w‖<1→
      stockFunction C (sourceCuspEquiv C j) f ((fillRadius:ℂ)*w*c)=
        diskFunction C j fillCut fillCut_pos (by norm_num [fillCut]) f w := by
  obtain ⟨c,hc,hgraph⟩ := actual_full_stock_center_weight C j
  refine ⟨c,hc,?_⟩
  intro f w hw
  by_cases hw0:w=0
  · subst w
    simp only [mul_zero,zero_mul,stockFunction_center,diskFunction_center]
  · have him : w∈expPhysical '' {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2} := by
      rw [expPhysical_image_positive_strip]
      exact ⟨hw0,hw⟩
    obtain ⟨p,hp,rfl⟩ := him
    let u := uniformHeight fillCut-uniformHeight normInnerCut+p.2
    have hu : uniformHeight fillCut<uniformHeight normInnerCut+u := by dsimp [u];linarith [hp.2]
    obtain ⟨v,hv,hpoint,_hwgt⟩ := hgraph p.1 u hu
    have hv0 : v.val=(fillRadius:ℂ)*expPhysical p*c := by
      rw [hv]
      exact congrArg (fun t:ℂ=>t*c) (stock_normalized_exp p.1 p.2)
    rw [←hv0,stockFunction_on_disk,←hpoint,extendFunction_old]
    rw [diskFunction_physical C j fillCut fillCut_pos (by norm_num [fillCut]) f p.1 ⟨p.2,hp.2.le⟩]
    congr 1
    unfold projectedPhysical
    congr 1
    congr 1
    exact physicalPoint_height_shift (uniformHeight normInnerCut) (uniformHeight fillCut) p.1 p.2
end WP.V5.Spectral.FilledFunction
