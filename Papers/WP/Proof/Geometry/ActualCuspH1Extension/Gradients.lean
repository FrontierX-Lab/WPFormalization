import Papers.WP.Proof.Geometry.ActualCuspH1Extension.Coordinates
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Papers.WP.Proof.Analysis.CuspPointH1.NullPoint

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspH1Extension
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspDiskFunction WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.CuspPointH1 WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The original actual positive cusp function in the FIXED real disk
coordinates used by the point-capacity theorem. -/
def planeFunction (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (p:Plane):ℂ:=
  diskFunction C j e he hes f (Complex.measurableEquivRealProd.symm p)

theorem planeFunction_contDiffOn (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    ContDiffOn ℝ 1 (planeFunction C j e he hes f) puncturedUnitDisk:=by
  apply (diskFunction_contDiffOn C j e he hes f hf).comp
    Complex.equivRealProdCLM.symm.contDiff.contDiffOn
  intro p hp
  rwa [←complex_puncture_preimage] at hp

theorem planeFunction_memLp (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:Measurable f)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group)):
    MemLp (planeFunction C j e he hes f) 2 (volume.restrict puncturedUnitDisk):=
  (actual_disk_function_memLp C j e he hes f hf hL2).comp_measurePreserving
    complex_puncture_measurePreserving

/-- Both original coordinate derivatives, not arbitrary witnesses. -/
lemma plane_derivatives (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet) (p:Plane) (hp:p∈puncturedUnitDisk):
    fderiv ℝ (planeFunction C j e he hes f) p (1,0)=
      fderiv ℝ (diskFunction C j e he hes f) (Complex.measurableEquivRealProd.symm p) 1 ∧
    fderiv ℝ (planeFunction C j e he hes f) p (0,1)=
      fderiv ℝ (diskFunction C j e he hes f) (Complex.measurableEquivRealProd.symm p) Complex.I:=by
  have hw:Complex.measurableEquivRealProd.symm p∈{w:ℂ|w≠0 ∧ ‖w‖<1}:=by
    rwa [←complex_puncture_preimage] at hp
  have hd:=(diskFunction_contDiffAt C j e he hes f hf _ hw).differentiableAt
    (by norm_num) |>.hasFDerivAt.comp p (Complex.equivRealProdCLM.symm.hasFDerivAt)
  change HasFDerivAt (planeFunction C j e he hes f) _ p at hd
  rw [hd.fderiv]
  constructor <;> rfl

/-- Exact actual source energy in the fixed real punctured disk. -/
theorem planeFunction_dirichlet (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻p in puncturedUnitDisk,ENNReal.ofReal
      (‖fderiv ℝ (planeFunction C j e he hes f) p (1,0)‖^2+
        ‖fderiv ℝ (planeFunction C j e he hes f) p (0,1)‖^2))=
      ∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group:=by
  rw [←actual_cusp_disk_dirichlet C j e he hes f hf,
    ←complex_puncture_measurePreserving.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  apply setLIntegral_congr_fun WP.V5.Spectral.CuspPointH1.Rebase.puncturedUnitDisk_open.measurableSet
  intro p hp
  dsimp only [euclideanEnergy]
  rw [(plane_derivatives C j e he hes f hf p hp).1,
    (plane_derivatives C j e he hes f hf p hp).2]

/-- Actual finite source Dirichlet energy supplies L2 for BOTH original
coordinate derivatives. Finiteness is the usual original H1 condition. -/
theorem plane_derivatives_memLp (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet)
    (hE:(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group)<⊤):
    MemLp (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (1,0)) 2
      (volume.restrict puncturedUnitDisk) ∧
    MemLp (fun p=>fderiv ℝ (planeFunction C j e he hes f) p (0,1)) 2
      (volume.restrict puncturedUnitDisk):=by
  let F:=planeFunction C j e he hes f
  have hC:=planeFunction_contDiffOn C j e he hes f hf
  have hopen:=WP.V5.Spectral.CuspPointH1.Rebase.puncturedUnitDisk_open
  have hsum:(∫⁻p in puncturedUnitDisk,ENNReal.ofReal
      (‖fderiv ℝ F p (1,0)‖^2+‖fderiv ℝ F p (0,1)‖^2))<⊤:=by
    rw [planeFunction_dirichlet C j e he hes f hf]
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hE
  have hdir (v:Plane) (hv:∀p,‖fderiv ℝ F p v‖^2≤
      ‖fderiv ℝ F p (1,0)‖^2+‖fderiv ℝ F p (0,1)‖^2):
      MemLp (fun p=>fderiv ℝ F p v) 2 (volume.restrict puncturedUnitDisk):=by
    have hc:ContinuousOn (fun p=>fderiv ℝ F p v) puncturedUnitDisk:=
      (hC.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
    have hm:AEStronglyMeasurable (fun p=>fderiv ℝ F p v)
        (volume.restrict puncturedUnitDisk):=hc.aestronglyMeasurable hopen.measurableSet
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine ⟨hm.norm.pow 2,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>sq_nonneg _))).mpr
    exact lt_of_le_of_lt (lintegral_mono (fun p=>ENNReal.ofReal_le_ofReal (hv p))) hsum
  exact ⟨hdir (1,0) (fun _=>le_add_of_nonneg_right (sq_nonneg _)),
    hdir (0,1) (fun _=>le_add_of_nonneg_left (sq_nonneg _))⟩

end WP.V5.Spectral.CuspH1Extension
