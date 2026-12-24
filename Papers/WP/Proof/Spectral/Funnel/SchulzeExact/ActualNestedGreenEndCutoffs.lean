import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! The auxiliary cutoffs and the Green observer use the same embedded
original end and the same complete radial readout. -/

noncomputable section
set_option autoImplicit false

open Set Function
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

/-- A physical auxiliary pair on a fixed end, with the support inclusions
needed by the two end cutoffs in the original differential identity. -/
structure ActualNestedGreenEndCutoffs (Γ : Subgroup SL(2, ℝ)) (V : Set ℍ)
    (J : OrbitSurface Γ → ℝ) {α : Type*} (p : α → ℍ) (r : α → ℝ)
    (l₁ u₁ l₂ u₂ : ℝ) where
  kappa : OrbitSurface Γ → ℝ
  outer : OrbitSurface Γ → ℝ
  continuousKappa : Continuous kappa
  continuousOuter : Continuous outer
  supportKappa : tsupport kappa ⊆ OrbitSurface.projection Γ '' V
  supportOuter : tsupport outer ⊆ OrbitSurface.projection Γ '' V
  smoothKappa : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (kappa q : ℂ)))
    UpperHalfPlane.upperHalfPlaneSet
  smoothOuter : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (outer q : ℂ)))
    UpperHalfPlane.upperHalfPlaneSet
  kappaOne : ∀ q ∈ tsupport J, kappa q = 1
  outerOne : ∀ q ∈ tsupport kappa, outer q = 1
  kappaReadout : ∀ x, actualGreenEndCutoffLift V kappa (p x) =
    physicalEndExteriorCutoff l₁ u₁ (r x)
  outerReadout : ∀ x, actualGreenEndCutoffLift V outer (p x) =
    physicalEndExteriorCutoff l₂ u₂ (r x)

/-- Complete physical coordinates transport the nesting of radial levels
to the closed support of the original quotient observer. -/
theorem actual_green_cutoff_one_on_inner_support_of_complete_readout
    (Γ : Subgroup SL(2, ℝ)) (V : Set ℍ) {α : Type*} (p : α → ℍ)
    (hp : V ⊆ range p) (r : α → ℝ) (l u l' u' : ℝ)
    (h₁ : l < u) (h₂ : l' < u') (hLevel : u' ≤ l) (J κ : OrbitSurface Γ → ℝ)
    (hκ : Continuous κ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V)
    (hRead : ∀ x, actualGreenEndCutoffLift V J (p x) = physicalEndExteriorCutoff l u (r x))
    (hRead' : ∀ x, actualGreenEndCutoffLift V κ (p x) = physicalEndExteriorCutoff l' u' (r x)) :
    ∀ q ∈ tsupport J, κ q = 1 := by
  have hClosed : IsClosed {q | κ q = 1} := isClosed_eq hκ continuous_const
  refine fun q hq => closure_minimal (t := {q | κ q = 1}) ?_ hClosed hq
  intro q hq
  obtain ⟨z,hz,rfl⟩ := hJ (subset_closure hq)
  obtain ⟨x,rfl⟩ := hp hz
  have h := hRead x
  have h' := hRead' x
  rw [actualGreenEndCutoffLift,indicator_of_mem hz] at h h'
  change κ (OrbitSurface.projection Γ (p x)) = 1
  change J (OrbitSurface.projection Γ (p x)) = _ at h
  change κ (OrbitSurface.projection Γ (p x)) = _ at h'
  have hRadial : l < r x := lt_of_not_ge fun hx =>
    hq (h.trans (physical_end_cutoffs_left h₁ hx).1)
  exact h'.trans (physical_end_cutoffs_right h₂ (hLevel.trans hRadial.le)).1

end WP.V5.Spectral.SchulzeExact
