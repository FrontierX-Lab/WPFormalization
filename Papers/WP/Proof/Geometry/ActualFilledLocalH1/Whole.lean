import Papers.WP.Proof.Geometry.ActualFilledLocalH1.Components
import Papers.WP.Proof.Geometry.ActualModifiedL2.WholeL2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLocalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedL2 WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Finite original energy yields BOTH global actual normalized
cotangents in L2 for the original derived area. No derivative-integrability
hypothesis or finite-energy field is inserted. -/
theorem actual_filled_components_memLp (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    MemLp (filledComponent C (extendFunction C f) 1) 2 (areaMeasure (actualWeight C)) ∧
    MemLp (filledComponent C (extendFunction C f) Complex.I) 2 (areaMeasure (actualWeight C)) := by
  have hfin:=actual_filled_energy_finite C f hf hE
  have hbound (v:ℂ) (hv:∀p:FilledPoint C.lift.group,
      ‖filledComponent C (extendFunction C f) v p‖^2≤actualFilledDensity C (extendFunction C f) p) :
      MemLp (filledComponent C (extendFunction C f) v) 2 (areaMeasure (actualWeight C)) := by
    have hm:AEStronglyMeasurable (filledComponent C (extendFunction C f) v) (areaMeasure (actualWeight C)) :=
      (filledComponent_measurable C (extendFunction C f) v).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine ⟨hm.norm.pow 2,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _=>sq_nonneg _))).mpr
    exact lt_of_le_of_lt (lintegral_mono (fun p=>ENNReal.ofReal_le_ofReal (hv p))) hfin
  constructor
  · apply hbound 1
    intro p
    rw [←filled_component_energy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply hbound Complex.I
    intro p
    rw [←filled_component_energy]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The actual product-plane derivative is the same original complex
cotangent. Invertibility of the REAL linear coordinate equivalence makes
this identity valid at centers too, without assuming differentiability. -/
theorem preferred_actual_derivative (p:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ) (z v:WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane) :
    fderiv ℝ (preferredFunction C p f) z v =
      fderiv ℝ (fun w:ℂ=>extendFunction C f ((chartAt ℂ p).symm w))
        (Complex.measurableEquivRealProd.symm z) (Complex.measurableEquivRealProd.symm v) := by
  change fderiv ℝ ((fun w:ℂ=>extendFunction C f ((chartAt ℂ p).symm w)) ∘
    Complex.equivRealProdCLM.symm) z v=_
  rw [Complex.equivRealProdCLM.symm.comp_right_fderiv]
  rfl

/-- All global/local complex H1 evidence for the SAME source extension.
No new H1 predicate is introduced: the components are the actual ones,
and the local relation is the original distributional IBP. The existing
real NormalWeakH1 definition will consume its real/imaginary parts. -/
theorem actual_filled_complex_h1_data (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    MemLp (extendFunction C f) 2 (areaMeasure (actualWeight C)) ∧
    MemLp (filledComponent C (extendFunction C f) 1) 2 (areaMeasure (actualWeight C)) ∧
    MemLp (filledComponent C (extendFunction C f) Complex.I) 2 (areaMeasure (actualWeight C)) ∧
    ∀i:ℕ,
      let p:=chartBase C i
      let U:=preferredDomain C p
      let F:=preferredFunction C p f
      (∀K:Set WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane,IsCompact K→K⊆U→MemLp F 2 (volume.restrict K)) ∧
      (∀K:Set WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane,IsCompact K→K⊆U→MemLp (fun v=>fderiv ℝ F v (1,0)) 2 (volume.restrict K)) ∧
      (∀K:Set WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane,IsCompact K→K⊆U→MemLp (fun v=>fderiv ℝ F v (0,1)) 2 (volume.restrict K)) ∧
      WP.V5.Stage1.FermiCollar.ClassicalTargets.WeakGradientOn U F
        (fun v=>fderiv ℝ F v (1,0)) (fun v=>fderiv ℝ F v (0,1)) := by
  have hm:=original_filled_memLp_modified C f hL2
  rw [←actual_weight_area_eq_modified_measure C] at hm
  obtain ⟨hx,hy⟩:=actual_filled_components_memLp C f hf hE
  exact ⟨hm,hx,hy,fun i=>actual_preferred_chart_local_h1 C (chartBase C i) f hf hL2 hE⟩
end WP.V5.Spectral.FilledLocalH1
