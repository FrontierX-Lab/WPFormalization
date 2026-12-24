import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualMeromorphicInitialWave

/-! The actual right source can use the literal initial series throughout its half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal ContDiff BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "J" => originalCompleteFormMass Γ

/-- The literal initial series and actual right resolvent wave both satisfy
the same smooth graph normalization. -/
theorem exists_actual_normalized_right_wave
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {T : ℝ} (hT : ∀ i, C.height i < T) :
    ∃ U : Fin C.count → ℂ → Q → ℂ,
      (∀ j s, 1 < s.re → U j s = originalInitialEisenstein Γ C j s) ∧
      (∀ j s, 1 / 2 < s.re → s.im ≠ 0 →
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (U j s))
          UpperHalfPlane.upperHalfPlaneSet ∧
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (U j s) z =
          s * (1 - s) * U j s (OrbitSurface.projection Γ z)) ∧
        MemLp (U j s - originalIncomingCuspWave Γ C j s T) 2 μ) := by
  classical
  have hRes (j : Fin C.count) (s : ℂ) (hs : 1 / 2 < s.re ∧ s.im ≠ 0) :=
    exists_actual_nonreal_resolvent_eisenstein_wave Γ C hG j s hs.1 hs.2 (hT j)
  let U (j : Fin C.count) (s : ℂ) : Q → ℂ :=
    if 1 < s.re then originalInitialEisenstein Γ C j s else
      if hs : 1 / 2 < s.re ∧ s.im ≠ 0 then (hRes j s hs).choose else 0
  refine ⟨U, fun j s hs => if_pos hs, fun j s hs hi => ?_⟩
  by_cases h : 1 < s.re
  · have hID := original_initial_eisenstein_identification Γ C
    obtain ⟨hS,hPDE⟩ := original_initial_eisenstein_smooth_eigenfunction_of_initial Γ C
      (originalInitialEisenstein Γ C) hID j s h
    have hLp := initial_eisenstein_minus_incoming_memLp_of_initial Γ C
      (originalInitialEisenstein Γ C) hID hArea j s h (hT j)
    simpa only [U, if_pos h] using And.intro hS (And.intro hPDE hLp)
  · simpa only [U, if_neg h, dite_eq_left (And.intro hs hi)] using
      (hRes j s ⟨hs,hi⟩).choose_spec

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
