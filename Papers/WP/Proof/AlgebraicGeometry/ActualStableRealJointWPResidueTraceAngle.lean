import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueLogChart

/-! Pullback of the actual one-form on an angular tangent vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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



variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}
open scoped Real
open Metric
open Drop.PuncturedStokes
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {R c : ℝ} {D d : ℂ → ℝ} {v : ℂ}

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere.Lift
variable {M : Type} {pr J : ℂ → M} {b : ℂ → ℂ}
  {F H : ℂ → Mat} {f : ℂ → ℝ}
local notation "𝔻" => ball (0 : ℂ) 1
local notation "β₀" => traceOn 𝔻 pr J F H f

theorem trace_angle (hl : liftsForm 𝔻 pr F H f)
    (hF : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ F p)
    (hH : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ H p)
    (hf : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ f p)
    (hb : Surface.Sphere.Lift.Branch 𝔻 pr (J ∘ Complex.exp) b v) :
    ContinuousAt β₀ (Complex.exp v) ∧
    β₀ (Complex.exp v) (Complex.I * Complex.exp v) =
      traceForm (F ∘ b) (H ∘ b) (f ∘ b) v Complex.I := by
  obtain ⟨l,ha,he,hk⟩ := exp_chart (v := v)
  have hc : Surface.Sphere.Lift.Branch 𝔻 pr (J ∘ Complex.exp) b (l (Complex.exp v)) := by
    rw [he]; exact hb
  have hd : Surface.Sphere.Lift.Branch 𝔻 pr J (b ∘ l) (Complex.exp v) := by
    refine ⟨hc.1.comp ha,hc.2.1,?_⟩
    exact (hc.2.2.comp_tendsto ha.continuousAt).trans (hk.mono fun w h => congrArg J h)
  have hh := hH _ hd.2.1
  have hx := hf _ hd.2.1
  refine ⟨(traceOn_read hl isOpen_ball hd (hF _ hd.2.1) hh hx).1.continuousAt, ?_⟩
  have h₁ : AnalyticAt ℂ Complex.exp v :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun w => (Complex.hasDerivAt_exp w).differentiableAt)
  have hp := traceOn_pull (v := J ∘ Complex.exp) hl
    h₁ Filter.EventuallyEq.rfl hd hh hx
  rw [traceOn_at hl hb] at hp
  rw [← exp_angle, hp]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
