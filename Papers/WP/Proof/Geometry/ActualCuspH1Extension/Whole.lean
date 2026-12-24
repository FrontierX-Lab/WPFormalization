import Papers.WP.Proof.Geometry.ActualCuspH1Extension.Gradients
import Papers.WP.Proof.Analysis.CuspPointH1.Rebase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspH1Extension
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspDiskFunction WP.V5.Spectral.CuspPointH1
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Actual original C1/H1 functions extend across the original single
filled cusp point. BOTH original coordinate derivatives and exact original
energy are retained; no arbitrary weak-gradient witness is substituted. -/
theorem actual_cusp_h1_original_derivatives (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e<1/4) (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group)<⊤):
    MemLp (planeFunction C j e he hes f) 2 (volume.restrict unitDisk) ∧
    MemLp (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (1,0)) 2
      (volume.restrict unitDisk) ∧
    MemLp (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (0,1)) 2
      (volume.restrict unitDisk) ∧
    WeakGradientOn unitDisk (planeFunction C j e he hes f)
      (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (1,0))
      (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (0,1)) ∧
    (∫⁻p in unitDisk,ENNReal.ofReal
      (‖fderiv ℝ (planeFunction C j e he hes f) p (1,0)‖^2+
        ‖fderiv ℝ (planeFunction C j e he hes f) p (0,1)‖^2))=
      ∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group:=by
  let F:=planeFunction C j e he hes f
  let gx:=fun p=>fderiv ℝ F p (1,0)
  let gy:=fun p=>fderiv ℝ F p (0,1)
  have hFM:=planeFunction_memLp C j e he hes f
    (actual_complex_surface_continuous C.lift.group f hf).measurable hL2
  have hGM:=plane_derivatives_memLp C j e he hes f hf hE
  have hgrad:=weakGradientOn_of_C1 Rebase.puncturedUnitDisk_open F
    (planeFunction_contDiffOn C j e he hes f hf)
  have hg:=Rebase.fixed_disk_original_gradients F gx gy hFM hGM.1 hGM.2 hgrad
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  exact (Rebase.fixed_disk_original_energy F gx gy hFM hGM.1 hGM.2 hgrad).2.trans
    (planeFunction_dirichlet C j e he hes f hf)

theorem actual_cusp_h1_extension (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e<1/4) (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group)<⊤):
    IsWeakH1 unitDisk (planeFunction C j e he hes f):=by
  have h:=actual_cusp_h1_original_derivatives C j e he hes f hf hL2 hE
  exact ⟨h.1,_,_,h.2.1,h.2.2.1,h.2.2.2.1⟩

end WP.V5.Spectral.CuspH1Extension
