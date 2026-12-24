import Papers.WP.Proof.Geometry.ActualFilledFunctionCoordinates.Center
import Papers.WP.Proof.Geometry.ActualCuspH1Extension.Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspDiskFunction WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.CuspH1Extension WP.V5.Spectral.CuspPointH1
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

lemma weakGradientOn_function_congr {Omega:Set Plane} {f g gx gy:Plane→ℂ}
    (h:WeakGradientOn Omega f gx gy) (he:f=ᵐ[volume.restrict Omega]g) :
    WeakGradientOn Omega g gx gy := by
  refine ⟨LocallyIntegrableOn.congr he h.1,h.2.1,h.2.2.1,?_⟩
  intro phi hphi hc hs
  have hx : (∫p in Omega,g p*(testX phi p:ℂ)) = ∫p in Omega,f p*(testX phi p:ℂ) := by
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
  have hy : (∫p in Omega,g p*(testY phi p:ℂ)) = ∫p in Omega,f p*(testY phi p:ℂ) := by
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
  rw [hx,hy]
  exact h.2.2.2 phi hphi hc hs

lemma unitDisk_complex_norm (p:Plane) (hp:p∈unitDisk) :
    ‖Complex.measurableEquivRealProd.symm p‖<1 := by
  have hsq : ‖Complex.measurableEquivRealProd.symm p‖^2<1 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change p.1*p.1+p.2*p.2<1
    simpa only [unitDisk,mem_ofPred_eq,pow_two] using hp
  nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm p)]

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The ORIGINAL full-stock function has actual weak derivatives through
its filled point, in the positive normalized original coordinate. ONE
phase precedes ALL functions, and the output uses the ORIGINAL actual
Frechet derivatives and exact old cusp energy, not arbitrary witnesses. -/
theorem actual_normalized_stock_h1 (j:Fin C.atlas.count) :
    ∃c:ℂ,‖c‖=1 ∧ ∀(f:OrbitSurface C.lift.group→ℂ)
      (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
      (_hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
      (_hE:(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
        ∂OrbitSurface.area C.lift.group)<⊤),
      let F:Plane→ℂ := fun p => stockFunction C (sourceCuspEquiv C j) f
        ((fillRadius:ℂ)*Complex.measurableEquivRealProd.symm p*c)
      MemLp F 2 (volume.restrict unitDisk) ∧
      MemLp (fun p=>fderiv ℝ F p (1,0)) 2 (volume.restrict unitDisk) ∧
      MemLp (fun p=>fderiv ℝ F p (0,1)) 2 (volume.restrict unitDisk) ∧
      WeakGradientOn unitDisk F (fun p=>fderiv ℝ F p (1,0)) (fun p=>fderiv ℝ F p (0,1)) ∧
      (∫⁻p in unitDisk,ENNReal.ofReal (‖fderiv ℝ F p (1,0)‖^2+‖fderiv ℝ F p (0,1)‖^2)) =
        ∫⁻x in cuspRegion C.lift.group fillCut (C.atlas.generator j),
          ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x) ∂OrbitSurface.area C.lift.group := by
  obtain ⟨c,hc,hfunc⟩ := actual_stock_function_normalized C j
  refine ⟨c,hc,?_⟩
  intro f hf hL2 hE
  let F:Plane→ℂ := fun p => stockFunction C (sourceCuspEquiv C j) f
    ((fillRadius:ℂ)*Complex.measurableEquivRealProd.symm p*c)
  let D := planeFunction C j fillCut fillCut_pos (by norm_num [fillCut]) f
  have hpoint : EqOn F D unitDisk := fun p hp => hfunc f _ (unitDisk_complex_norm p hp)
  have hderiv (p:Plane) (hp:p∈unitDisk) : fderiv ℝ F p=fderiv ℝ D p := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [Rebase.unitDisk_open.mem_nhds hp] with q hq
    exact hpoint hq
  have he : F=ᵐ[volume.restrict unitDisk]D := by
    filter_upwards [ae_restrict_mem Rebase.unitDisk_open.measurableSet] with p hp
    exact hpoint hp
  have hx : (fun p=>fderiv ℝ F p (1,0))=ᵐ[volume.restrict unitDisk](fun p=>fderiv ℝ D p (1,0)) := by
    filter_upwards [ae_restrict_mem Rebase.unitDisk_open.measurableSet] with p hp
    rw [hderiv p hp]
  have hy : (fun p=>fderiv ℝ F p (0,1))=ᵐ[volume.restrict unitDisk](fun p=>fderiv ℝ D p (0,1)) := by
    filter_upwards [ae_restrict_mem Rebase.unitDisk_open.measurableSet] with p hp
    rw [hderiv p hp]
  have h := actual_cusp_h1_original_derivatives C j fillCut fillCut_pos (by norm_num [fillCut]) f hf hL2 hE
  refine ⟨(memLp_congr_ae he).mpr h.1,(memLp_congr_ae hx).mpr h.2.1,
    (memLp_congr_ae hy).mpr h.2.2.1,?_,?_⟩
  · exact Rebase.unit_gradient_congr (weakGradientOn_function_congr h.2.2.2.1 he.symm) hx hy
  · calc
      _ = ∫⁻p in unitDisk,ENNReal.ofReal (‖fderiv ℝ D p (1,0)‖^2+‖fderiv ℝ D p (0,1)‖^2) := by
        apply setLIntegral_congr_fun Rebase.unitDisk_open.measurableSet
        intro p hp
        change ENNReal.ofReal (‖fderiv ℝ F p (1,0)‖^2+‖fderiv ℝ F p (0,1)‖^2)=_
        rw [hderiv p hp]
      _ = _ := h.2.2.2.2
end WP.V5.Spectral.FilledFunction
