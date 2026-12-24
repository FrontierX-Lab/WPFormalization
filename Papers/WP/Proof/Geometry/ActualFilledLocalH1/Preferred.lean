import Papers.WP.Proof.Geometry.ActualFilledLocalH1.LocalC1
import Papers.WP.Proof.Geometry.ActualFilledGradient.OldFunction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLocalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledFunction
open WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.StockWeakSimilarity WP.V5.Spectral.SourceCuspFilling
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

def preferredDomain (p:FilledPoint C.lift.group) : Set Plane :=
  Complex.measurableEquivRealProd.symm ⁻¹' (chartAt ℂ p).target

def preferredFunction (p:FilledPoint C.lift.group) (f:OrbitSurface C.lift.group→ℂ) (v:Plane) : ℂ :=
  extendFunction C f ((chartAt ℂ p).symm (Complex.measurableEquivRealProd.symm v))

lemma preferredDomain_open (p:FilledPoint C.lift.group) : IsOpen (preferredDomain C p) :=
  (chartAt ℂ p).open_target.preimage Complex.equivRealProdCLM.symm.continuous

lemma preferred_old_C1 (q:OrbitSurface C.lift.group) (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (preferredFunction C (oldPoint C.lift.group q) f)
      (preferredDomain C (oldPoint C.lift.group q)) := by
  have hm:MapsTo Complex.equivRealProdCLM.symm (preferredDomain C (oldPoint C.lift.group q))
      UpperHalfPlane.upperHalfPlaneSet := by
    intro v hv
    apply oldChart_target_im C.lift.group q
    change Complex.measurableEquivRealProd.symm v∈(oldFilledChart C.lift.group q).target at hv
    rw [oldFilledChart_target] at hv
    exact hv
  have h := hf.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn hm
  apply h.congr
  intro v hv
  exact original_old_function_equals_lift C f q _ (hm hv)

/-- Every ORIGINAL preferred chart, including full stock centers, has
the genuine complex weak derivatives and all three local L2 properties.
The derivative representatives are still the ACTUAL Frechet derivatives. -/
theorem actual_preferred_chart_local_h1 (p:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    let U:=preferredDomain C p
    let F:=preferredFunction C p f
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp F 2 (volume.restrict K)) ∧
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp (fun v=>fderiv ℝ F v (1,0)) 2 (volume.restrict K)) ∧
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp (fun v=>fderiv ℝ F v (0,1)) 2 (volume.restrict K)) ∧
    WeakGradientOn U F (fun v=>fderiv ℝ F v (1,0)) (fun v=>fderiv ℝ F v (0,1)) := by
  cases p with
  | inl q =>
    exact c1_actual_local_h1 (preferredDomain_open C _) _ (preferred_old_C1 C q f hf)
  | inr c =>
    let j:Fin C.atlas.count:=(sourceCuspEquiv C).symm c
    have hj:sourceCuspEquiv C j=c := (sourceCuspEquiv C).apply_symm_apply c
    have h:=actual_stock_chart_h1 C j f hf hL2 hE
    rw [hj] at h
    have hd:preferredDomain C (newPoint C.lift.group c)=actualStockDomain := by
      change Complex.measurableEquivRealProd.symm ⁻¹' (centerFilledChart C.lift.group c).target=actualStockDomain
      rw [centerFilledChart_target]
      rfl
    change (∀K:Set Plane,IsCompact K→K⊆preferredDomain C (newPoint C.lift.group c)→
      MemLp (preferredFunction C (newPoint C.lift.group c) f) 2 (volume.restrict K)) ∧
      (∀K:Set Plane,IsCompact K→K⊆preferredDomain C (newPoint C.lift.group c)→
        MemLp (fun v=>fderiv ℝ (preferredFunction C (newPoint C.lift.group c) f) v (1,0)) 2 (volume.restrict K)) ∧
      (∀K:Set Plane,IsCompact K→K⊆preferredDomain C (newPoint C.lift.group c)→
        MemLp (fun v=>fderiv ℝ (preferredFunction C (newPoint C.lift.group c) f) v (0,1)) 2 (volume.restrict K)) ∧
      WeakGradientOn (preferredDomain C (newPoint C.lift.group c))
        (preferredFunction C (newPoint C.lift.group c) f)
        (fun v=>fderiv ℝ (preferredFunction C (newPoint C.lift.group c) f) v (1,0))
        (fun v=>fderiv ℝ (preferredFunction C (newPoint C.lift.group c) f) v (0,1))
    simp_rw [hd]
    refine ⟨?_,?_,?_,h.2.2.2.1⟩
    · intro K _ hK
      exact h.1.mono_measure (Measure.restrict_mono_set volume hK)
    · intro K _ hK
      exact h.2.1.mono_measure (Measure.restrict_mono_set volume hK)
    · intro K _ hK
      exact h.2.2.1.mono_measure (Measure.restrict_mono_set volume hK)
end WP.V5.Spectral.FilledLocalH1
