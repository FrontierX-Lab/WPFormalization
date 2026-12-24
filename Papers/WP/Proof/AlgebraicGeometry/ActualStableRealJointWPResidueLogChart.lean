import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueAngle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPChartDensity

/-! Regularity on all angular sectors by local inverse branches. -/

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

theorem exp_chart {v : ℂ} :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l (Complex.exp v) ∧ l (Complex.exp v) = v ∧
      ∀ᶠ w in 𝓝 (Complex.exp v), Complex.exp (l w) = w := by
  obtain ⟨l,hl⟩ := log_branch (Complex.exp_ne_zero v)
  have ha : AnalyticAt ℂ l (Complex.exp v) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hl.mono fun _ h => h.1.differentiableAt (by simp))
  refine ⟨fun w => l w + (v - l (Complex.exp v)), ha.add analyticAt_const, by ring, ?_⟩
  filter_upwards [hl] with w hw
  rw [Complex.exp_add,Complex.exp_sub,hl.self_of_nhds.2,hw.2,
    div_self (Complex.exp_ne_zero v),mul_one]

theorem scalar_reg
    (he : ∀ w : ℂ, w.re < R → d (Complex.exp w) = D w - c / (2 * π) * w.im)
    (hv : v.re < R) (hd : ContDiffAt ℝ ∞ D v) :
    ContDiffAt ℝ ∞ d (Complex.exp v) := by
  obtain ⟨l,hl,heq,hk⟩ := exp_chart (v := v)
  have hu : ContDiffAt ℝ ∞ (fun w : ℂ => D w - c / (2 * π) * w.im) v :=
    hd.sub (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt)
  have ht : Tendsto l (𝓝 (Complex.exp v)) (𝓝 v) := by
    simpa only [heq] using (show Tendsto l (𝓝 (Complex.exp v)) (𝓝 (l (Complex.exp v)))
      from hl.continuousAt)
  have hh := (show ContDiffAt ℝ ∞ (fun w : ℂ => D w - c / (2 * π) * w.im) (l (Complex.exp v))
    by rw [heq]; exact hu).comp _ (hl.contDiffAt.restrict_scalars ℝ)
  apply hh.congr_of_eventuallyEq
  filter_upwards [hk,ht.eventually (near_half hv)] with w hw h
  exact (congrArg d hw.symm).trans (he _ h)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
