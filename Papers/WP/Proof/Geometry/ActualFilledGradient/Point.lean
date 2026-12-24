import Papers.WP.Proof.Geometry.ActualFilledGradient.OldFunction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledGradient
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The coordinate energy read using the ACTUAL atlas and its original
first-chart selector; no new gradient or compatibility field is supplied. -/
def actualFilledDensity (f:FilledPoint C.lift.group→ℂ) (p:FilledPoint C.lift.group) : ℝ :=
  let i:=chartIndex (actualAtlas C) p
  euclideanEnergy (fun z:ℂ=>f (((actualAtlas C).chart i).symm z))
    (((actualAtlas C).chart i) p) / pointWeight (actualWeight C) p

/-- At every original point, ANY original filled chart gives precisely
the old density divided by the true positive modification factor. -/
theorem actual_any_chart_density (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (p:FilledPoint C.lift.group) (q:OrbitSurface C.lift.group)
    (hq:oldPoint C.lift.group q∈(chartAt ℂ p).source) :
    euclideanEnergy (fun z:ℂ=>extendFunction C f ((chartAt ℂ p).symm z))
      ((chartAt ℂ p) (oldPoint C.lift.group q)) /
      pointCoefficient C p ((chartAt ℂ p) (oldPoint C.lift.group q)) =
      complexSurfaceGradientDensity C.lift.group f hf q/oldModifiedFactor C q := by
  let z:ℂ:=(chartAt ℂ p) (oldPoint C.lift.group q)
  have hpz:z∈(chartAt ℂ p).target := (chartAt ℂ p).map_source hq
  have hinv:(chartAt ℂ p).symm z=oldPoint C.lift.group q := (chartAt ℂ p).left_inv hq
  have hz:z∈((chartAt ℂ p).symm.trans (chartAt ℂ (oldPoint C.lift.group q))).source := by
    change z∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm z∈(chartAt ℂ (oldPoint C.lift.group q)).source
    exact ⟨hpz,by rw [hinv];exact mem_chart_source ℂ _⟩
  have him:0<((chartAt ℂ q) q).im := oldChart_target_im C.lift.group q _
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
  have hd:=original_old_function_differentiable C f hf q ((chartAt ℂ q) q) him
  have ht:(chartAt ℂ (oldPoint C.lift.group q)) ((chartAt ℂ p).symm z)=(chartAt ℂ q) q := by
    rw [hinv]
    exact oldFilledChart_oldPoint C.lift.group q q
  have h:=actual_original_chart_energy_invariant C (extendFunction C f) p (oldPoint C.lift.group q) z hz (by
    rw [ht]
    change DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group q).symm w)) ((chartAt ℂ q) q)
    exact hd)
  rw [ht] at h
  have ho:=actual_old_chart_density C f hf q ((chartAt ℂ q) q)
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
  rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at ho
  exact h.trans ho

/-- Exact first-chart energy at every old point, independently of which
finite-cover entry was selected there. Centers will be handled by the
already proved zero-center-mass identity. -/
theorem actual_filled_density_old (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (q:OrbitSurface C.lift.group) :
    actualFilledDensity C (extendFunction C f) (oldPoint C.lift.group q)=
      complexSurfaceGradientDensity C.lift.group f hf q/oldModifiedFactor C q := by
  exact actual_any_chart_density C f hf (chartBase C (chartIndex (actualAtlas C) (oldPoint C.lift.group q))) q
    (chartIndex_mem (actualAtlas C) (oldPoint C.lift.group q))
end WP.V5.Spectral.FilledGradient
