import Papers.WP.Proof.Spectral.ActualCuspSubquarter.FiniteSubquarter
import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.BoundedEmbeddedBand
import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.FiniteDimension
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeEigenspaceIdentification
import Papers.WP.Proof.Spectral.ActualSmoothL2.Support
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum
import Papers.WP.Proof.Spectral.OperatorFormCore.DiscreteSpectrumBelowEssential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A fixed orthonormal indexing of the literal point spectrum on the
original surface, including the ground and all embedded eigenspaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.ActualSmoothL2

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "V" => ActualPDE.L2Space Γ
local notation "A" => laplacian Γ hG

/-- All point eigenvalues of the original self-adjoint realization. -/
abbrev OriginalPointEnergy := {ℓ : ℝ // IsEigenvalue A ℓ}

/-- Original point eigenvalues are nonnegative. -/
theorem original_point_energy_nonnegative (ℓ : OriginalPointEnergy Γ hG) : 0≤ℓ.val := by
  have hClosed : (A).IsClosed := by
    change IsClosed (((A).graph : Submodule ℂ (V×V)) : Set (V×V))
    rw [laplacian_graph]
    exact isClosed_closure
  exact nonnegative_selfAdjoint_realSpectrum_subset A (laplacian_selfAdjoint Γ hG)
    hClosed (laplacian_nonnegative Γ hG) (isEigenvalue_mem_realSpectrum A ℓ.property)

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Compact intervals contain finitely many distinct original point
energies, so the full point-energy indexing is countable. -/
theorem original_point_energy_countable : Countable (OriginalPointEnergy Γ hG) := by
  let L := {ℓ : ℝ | 0<ℓ ∧ ℓ<1/4 ∧ IsEigenvalue A ℓ}
  let H (n : ℕ) := {ℓ : ℝ | ℓ ∈ Icc (1/4:ℝ) ((n:ℝ)+1) ∧ IsEigenvalue A ℓ}
  have hL : L.Finite := finite_actual_positive_subquarter_eigenvalues Γ hG
  have hH (n : ℕ) : (H n).Finite := finite_actual_embedded_eigenvalues_bounded Γ hG
    ((n:ℝ)+1) (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have hC : (({0} : Set ℝ) ∪ L ∪ ⋃ n, H n).Countable :=
    ((countable_singleton _).union hL.countable).union (countable_iUnion fun n => (hH n).countable)
  apply (hC.mono ?_).to_subtype
  intro ℓ hℓ
  have h₀ := original_point_energy_nonnegative Γ hG ⟨ℓ,hℓ⟩
  rcases eq_or_lt_of_le h₀ with hZ|hPos
  · exact Or.inl (Or.inl (mem_singleton_iff.mpr hZ.symm))
  · rcases lt_or_ge ℓ (1/4) with hLow|hHigh
    · exact Or.inl (Or.inr ⟨hPos,hLow,hℓ⟩)
    · obtain ⟨n,hn⟩ := exists_nat_ge ℓ
      exact Or.inr (mem_iUnion.mpr ⟨n,⟨hHigh,hn.trans (le_add_of_nonneg_right zero_le_one)⟩,hℓ⟩)

/-- The fixed finite point multiplicity index at each actual energy. -/
abbrev OriginalPointMode := Σ ℓ : OriginalPointEnergy Γ hG,
  Fin (Module.finrank ℂ (eigenspace A ℓ.val))

theorem original_point_mode_countable : Countable (OriginalPointMode Γ hG) := by
  let _ : Countable (OriginalPointEnergy Γ hG) := original_point_energy_countable Γ hG
  infer_instance

/-- Choose an orthonormal basis inside each genuine original eigenspace. -/
def originalPointEnergyBasis (ℓ : OriginalPointEnergy Γ hG) :
    OrthonormalBasis (Fin (Module.finrank ℂ (eigenspace A ℓ.val))) ℂ (eigenspace A ℓ.val) := by
  let _ : FiniteDimensional ℂ (eigenspace A ℓ.val) := finite_dimensional_actual_eigenspace Γ hG ℓ.val
  exact stdOrthonormalBasis ℂ (eigenspace A ℓ.val)

/-- The particular point mode uses its literal ambient physical L². -/
def originalPointModeVector (z : OriginalPointMode Γ hG) : V :=
  (originalPointEnergyBasis Γ hG z.1 z.2).val

/-- Each chosen original point mode has its real smooth physical
eigenfunction representative and the same L² class. -/
theorem exists_original_point_mode_representative (z : OriginalPointMode Γ hG) :
    ∃ u : ActualPDE.Surface Γ→ℂ, ∃ hu : ActualPDE.IsSmoothSquareIntegrable Γ u,
      Continuous u ∧ hu.2.toLp u=originalPointModeVector Γ hG z := by
  have he : originalPointModeVector Γ hG z ∈ eigenspace A z.1.val :=
    (originalPointEnergyBasis Γ hG z.1 z.2).property
  have he' : originalPointModeVector Γ hG z ∈ ActualPDE.eigenL2Vectors Γ z.1.val := by
    rw [←native_eigenspace_eq_of_isSelfAdjoint Γ hG (laplacian_selfAdjoint Γ hG) z.1.val]
    exact he
  obtain ⟨u,hu,hEq⟩ := he'
  exact ⟨u,hu.1,original_smooth_continuous Γ u hu.1,hEq⟩

end WP.V5.Stage1.RegularizedHeat
