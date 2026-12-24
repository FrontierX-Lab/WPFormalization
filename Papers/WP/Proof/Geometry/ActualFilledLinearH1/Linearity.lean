import Papers.WP.Proof.Geometry.ActualFilledLocalH1.RealParts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLinearH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledLocalH1 WP.V5.Task2.CriticalMoving Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma extend_new_zero (f:OrbitSurface C.lift.group→ℂ) (c:ParabolicCuspClass C.lift.group) :
    extendFunction C f (newPoint C.lift.group c)=0 := by
  exact Function.extend_apply' f (fun _=>0) (newPoint C.lift.group c) (by simp [oldPoint,newPoint])

lemma extension_add (f g:OrbitSurface C.lift.group→ℂ) :
    extendFunction C (f+g)=extendFunction C f+extendFunction C g := by
  funext p
  cases p with
  | inl q =>
    change extendFunction C (f+g) (oldPoint C.lift.group q)=
      extendFunction C f (oldPoint C.lift.group q)+extendFunction C g (oldPoint C.lift.group q)
    rw [extendFunction_old,extendFunction_old,extendFunction_old]
    rfl
  | inr c =>
    change extendFunction C (f+g) (newPoint C.lift.group c)=
      extendFunction C f (newPoint C.lift.group c)+extendFunction C g (newPoint C.lift.group c)
    rw [extend_new_zero,extend_new_zero,extend_new_zero,add_zero]

lemma extension_smul (a:ℝ) (f:OrbitSurface C.lift.group→ℂ) :
    extendFunction C (a • f)=a • extendFunction C f := by
  funext p
  cases p with
  | inl q =>
    change extendFunction C (a • f) (oldPoint C.lift.group q)=a • extendFunction C f (oldPoint C.lift.group q)
    rw [extendFunction_old,extendFunction_old]
    rfl
  | inr c =>
    change extendFunction C (a • f) (newPoint C.lift.group c)=a • extendFunction C f (newPoint C.lift.group c)
    rw [extend_new_zero,extend_new_zero,smul_zero]

/-- Every original preferred coordinate away from zero is an ORIGINAL
old point: in old charts imaginary height is positive; in center charts
this is the literal punctured disk, not a numerical genus inference. -/
lemma preferred_nonzero_is_old (p:FilledPoint C.lift.group) (z:ℂ)
    (hz:z∈(chartAt ℂ p).target) (h0:z≠0) :
    ∃q:OrbitSurface C.lift.group,(chartAt ℂ p).symm z=oldPoint C.lift.group q := by
  cases p with
  | inl q => exact ⟨(chartAt ℂ q).symm z,oldFilledChart_symm_apply C.lift.group q z⟩
  | inr c =>
    change z∈(centerFilledChart C.lift.group c).target at hz
    have hn:‖z‖<fillRadius:=by simpa only [centerFilledChart_target,Set.mem_ofPred_eq] using hz
    refine ⟨classDiskMap C.lift.group fillCut fillCut_pos c ⟨z,h0,hn⟩,?_⟩
    change (centerFilledChart C.lift.group c).symm z=_
    rw [centerFilledChart_symm_apply C.lift.group c z hn]
    exact centerChart_puncture C.lift.group c ⟨z,h0,hn⟩

/-- ACTUAL differentiability in every original filled chart at all its
old points. This is enough for linearity of derivatives; no smoothness
at a filled center is falsely presumed. -/
lemma original_chart_differentiable_at_old (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (p:FilledPoint C.lift.group) (z:ℂ) (hz:z∈(chartAt ℂ p).target)
    (q:OrbitSurface C.lift.group) (hq:(chartAt ℂ p).symm z=oldPoint C.lift.group q) :
    DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f ((chartAt ℂ p).symm w)) z := by
  let g:=(chartAt ℂ p).symm.trans (chartAt ℂ (oldPoint C.lift.group q))
  have hdom:z∈g.source := by
    change z∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm z∈(chartAt ℂ (oldPoint C.lift.group q)).source
    exact ⟨hz,by rw [hq];exact mem_chart_source ℂ _⟩
  have hga:AnalyticAt ℂ g z:=
    ((filled_transition C.lift.group (chartAt ℂ p) (chartAt ℂ (oldPoint C.lift.group q))
      (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ _)).contDiffAt (g.open_source.mem_nhds hdom)).analyticAt
  have he:g z=(chartAt ℂ q) q := by
    change (chartAt ℂ (oldPoint C.lift.group q)) ((chartAt ℂ p).symm z)=_
    rw [hq]
    exact oldFilledChart_oldPoint C.lift.group q q
  have hdiff:DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f ((chartAt ℂ (oldPoint C.lift.group q)).symm w)) (g z) := by
    rw [he]
    change DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group q).symm w)) ((chartAt ℂ q) q)
    exact original_old_function_differentiable C f hf q _
      (oldChart_target_im C.lift.group q _ ((chartAt ℂ q).map_source (mem_chart_source ℂ q)))
  have hfun:(fun w:ℂ=>extendFunction C f ((chartAt ℂ p).symm w)) =ᶠ[𝓝 z]
      (fun w:ℂ=>extendFunction C f ((chartAt ℂ (oldPoint C.lift.group q)).symm w)) ∘ g := by
    filter_upwards [g.open_source.mem_nhds hdom] with w hw
    change w∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm w∈(chartAt ℂ (oldPoint C.lift.group q)).source at hw
    change extendFunction C f ((chartAt ℂ p).symm w)=
      extendFunction C f ((chartAt ℂ (oldPoint C.lift.group q)).symm ((chartAt ℂ (oldPoint C.lift.group q)) ((chartAt ℂ p).symm w)))
    rw [(chartAt ℂ (oldPoint C.lift.group q)).left_inv hw.2]
  exact (hdiff.comp z (hga.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq hfun
end WP.V5.Spectral.FilledLinearH1
