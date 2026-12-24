import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPhysicalPaths

/-! Contraction of the normalized Levi form against genuine twists of marked representations. -/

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
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => Fin (pantsDimension g n) → ℝ

namespace SmoothCurves.Scalar

def Hamiltonian (D : ReferencePants G P g) (N : Scalar hr L)
    (i : Idx) (u : V → X₀) (x : V) : Prop :=
  ∀ j : Fin d₀, ∃ (γ : ℝ → V) (s : ℝ), γ 0 = x ∧ DifferentiableAt ℝ γ 0 ∧
    (∀ᶠ t in 𝓝 0, Moves D j (u x) (u (γ t)) t) ∧ s * s = 1 ∧
      ∀ v, N.levi i x v (deriv γ 0) = s * fderiv ℝ (cuff D j ∘ u) x v

theorem twist_of_hamiltonian (N : Scalar hr L) (i : Idx) (u : V → X₀) (x : V)
    (h : N.Hamiltonian hr D i u x) (hu : ContDiffAt ℝ 1 (coords F ∘ u) x) :
    N.TwistEquations i x (coords F ∘ u) := by
  have hd := hu.differentiableAt one_ne_zero
  refine ⟨hu,fun j => ?_⟩
  obtain ⟨γ,s,hγ,hγ',ht,hs,hc⟩ := h j
  exact ⟨deriv γ 0,s,hs,twist_derivative F u j hd γ hγ hγ' ht,fun v => by
    rw [hc,cuff_derivative F u j hd]⟩

end SmoothCurves.Scalar

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
