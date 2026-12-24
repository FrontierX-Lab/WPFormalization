import Papers.WP.Proof.Spectral.Joint.JointSpectralMeasurements
import Papers.WP.Proof.Spectral.Joint.ResidualProjectedLow
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreBandActual
import Papers.WP.Proof.Spectral.Joint.ActualJointCuspFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalPositive

/-! Regularity of the actual WP spectrum using the marked cusp generators. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Probability WP.V5.Task2.CriticalMoving.Joint

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

set_option maxHeartbeats 3200000 in
-- The measured deck group, cusp labelling and Laplacian share a dependent index.
/-- The residual spectral measure of the actual family is Borel on all low-energy sets. -/
theorem actual_joint_residual_low_measurable
    (g n : ℕ) (st : Stable g n) (S : Set ActualOperator.LowEnergy) (hS : MeasurableSet S) :
    Measurable (fun X => Cusps.residualLowMeasure
      ((literalCuspData W₀ γ₀).atlas g n st X) (γ₀ g n st X) S) := by
  let F := literalFamily W₀ γ₀ g n st
  let h : Measurable ((B₀).group g n st) := ((B₀).measurableGroup g n st).subtype_mk
  let C : ∀ X, Cusps.CuspAtlas (F.lift X).group :=
    fun X => (literalCuspData W₀ γ₀).atlas g n st X
  let σ : ∀ X, Fin n ≃ Fin (C X).count :=
    fun X => (((W₀).typeData g n st).sourceCusps X).labels
  let V := fun X (j : Fin n) => Cusps.cuspBand (C X) (σ X j)
  let R := liftedMeasurableCore F h
  have hv : ∀ j i, Measurable (fun X => V X j (R.sample X i).1) := by
    intro j i
    obtain ⟨c,hc,he⟩ := actual_joint_measurable_cusp_frame g n st j
    exact measurable_sample_band F h C (fun X => σ X j) c hc
      (fun X => Or.inl (he X)) i
  convert R.measurable_projected_low V hv S hS using 1
  funext X
  exact congrArg (fun m : Measure ActualOperator.LowEnergy => m S)
    (MeasurableCore.projectedLowMeasure_eq_residualLowMeasure F C σ X).symm

set_option maxHeartbeats 2200000 in
-- Convert from the stable canonical marked model to the joint WP source.
/-- All required spectral regularity for the canonical WP family. -/
theorem actual_joint_spectral_regularity : SpectralClassicalRegularity W₀ γ₀ := by
  refine source_spectral_regularity_of_residual_eval W₀ γ₀ ?_
    actual_joint_residual_low_measurable
  intro g n st hz
  have hp : 0 < ((G₀).wpMeasure g n (fun _ => 0) univ).toReal :=
    actualWP_mass_pos ⟨g,n,st,fun _ => 0,fun _ => le_rfl⟩
  exact hp.ne' (congrArg ENNReal.toReal hz)

end WP.V5.GenuineChildCut
