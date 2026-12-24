import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueTraceAngle

/-! Exact angular defect after removal of a peripheral primitive. -/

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

def renormalized (X : Mat) (H : ℂ → Mat) (f : ℂ → ℝ) (w : ℂ) :=
  trace X (H w) - f w

theorem renorm_smooth (X : Mat) (hh : ContDiffAt ℝ ∞ H v) (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (renormalized X H f) v :=
  ((dot X).contDiff.contDiffAt.comp v hh).sub hf

theorem renorm_dir (X : Mat) (hh : ContDiffAt ℝ ∞ H v) (hf : ContDiffAt ℝ ∞ f v) :
    fderiv ℝ (renormalized X H f) v Complex.I =
      trace X (fderiv ℝ H v Complex.I) - fderiv ℝ f v Complex.I := by
  have hd := ((dot X).hasFDerivAt.comp v
    (hh.differentiableAt (by simp)).hasFDerivAt).sub
    (hf.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((dot X) ∘ H - f) v Complex.I = _
  rw [hd.fderiv]
  rfl

theorem renorm_angle
    (he : ∀ w : ℂ, w.re < R → d (Complex.exp w) =
      renormalized X H f w - c / (2 * π) * w.im)
    (hv : v.re < R) (hh : ContDiffAt ℝ ∞ H v) (hf : ContDiffAt ℝ ∞ f v)
    (F : ℂ → Mat) :
    ContDiffAt ℝ ∞ d (Complex.exp v) ∧
      traceForm F H f v Complex.I - (c / (2 * π) +
        fderiv ℝ d (Complex.exp v) (Complex.I * Complex.exp v)) =
      trace (F v - X) (fderiv ℝ H v Complex.I) := by
  have hd := renorm_smooth X hh hf
  have hs := scalar_reg he hv hd
  refine ⟨hs, ?_⟩
  rw [angle_scalar he hd hs hv, renorm_dir X hh hf, traceForm_eval, trace_comm (_ - _),
    trace_sub, trace_comm _ (F v), trace_comm _ X]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
