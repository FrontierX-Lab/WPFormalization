import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLogDerivative

/-! Local frames related by time-independent changes give a smooth global variation field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


def velocityField (U : ℂ → ℝ → PSL2) (z : ℂ) : Mat := by
  classical
  exact if h : ∃ X, Jet (U z) X then h.choose else 0

def LocalFrame (U : ℂ → ℝ → PSL2) (z : ℂ) (A : ℝ × ℂ → SL₂) : Prop :=
  ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (mat A) (0, y) ∧
    ∃ k : PSL2, ∀ᶠ t in 𝓝 (0 : ℝ), proj (A (t, y)) * k = U y t

variable {U : ℂ → ℝ → PSL2} {z : ℂ} {A : ℝ × ℂ → SL₂}

theorem local_jet (h : LocalFrame U z A) :
    ∀ᶠ y in 𝓝 z, Jet (U y) (generatorField A y) := by
  filter_upwards [h] with y hy
  obtain ⟨hs,k,hk⟩ := hy
  have ht := ((generator_jet hs).mul (Jet.const k)).congr hk
  simpa only [map_zero,add_zero] using ht

theorem local_field (h : LocalFrame U z A) :
    velocityField U =ᶠ[𝓝 z] generatorField A := by
  classical
  filter_upwards [local_jet h] with y hy
  have hj : ∃ X, Jet (U y) X := ⟨_,hy⟩
  rw [velocityField,dite_eq_left hj]
  exact hj.choose_spec.unique hy

theorem field_jet (h : LocalFrame U z A) : Jet (U z) (velocityField U z) := by
  rw [(local_field h).self_of_nhds]
  exact (local_jet h).self_of_nhds

theorem field_smooth (h : LocalFrame U z A) : ContDiffAt ℝ ∞ (velocityField U) z :=
  (generator_smooth h.self_of_nhds.1).congr_of_eventuallyEq (local_field h)

theorem field_derivative (h : LocalFrame U z A) (w : ℂ) {Y : ℝ → Mat}
    (hY : DifferentiableAt ℝ Y 0)
    (hy : ∀ᶠ t in 𝓝 (0 : ℝ), slice (mat A) (0, w) (t, z) = mat A (t, z) * Y t) :
    fderiv ℝ (velocityField U) z w = act (proj (A (0, z))) (fderiv ℝ Y 0 1) := by
  rw [(local_field h).fderiv_eq]
  have ha := h.self_of_nhds.1
  exact moving_adjoint ha w ((generator_smooth ha).differentiableAt (by simp)) hY
    (Eventually.of_forall (generator_eq A)) hy _ rfl
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
