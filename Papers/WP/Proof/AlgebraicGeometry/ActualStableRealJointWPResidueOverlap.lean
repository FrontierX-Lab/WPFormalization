import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueChart

/-! Pullback of the descended trace on overlaps of actual fibre charts. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {F H : ℂ → Mat} {p : ℂ} {f : ℂ → ℝ}

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere.Lift

variable {M : Type} {π : ℂ → M} {s : Set ℂ} {v : ℂ → M} {b : ℂ → ℂ}
  {δ : Deck G.val → ℂ → ℂ} {l : ℂ → ℂ}

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

theorem traceOn_pull (hl : liftsForm s π F H f) {τ : ℂ → ℂ}
    (ht : AnalyticAt ℂ τ p) {v' : ℂ → M} (hv : v =ᶠ[𝓝 p] v' ∘ τ)
    (hb : Surface.Sphere.Lift.Branch s π v' b (τ p))
    (hH : ContDiffAt ℝ ∞ H (b (τ p))) (hf : ContDiffAt ℝ ∞ f (b (τ p))) :
    traceOn s π v F H f p = (traceOn s π v' F H f (τ p)).comp (fderiv ℝ τ p) := by
  have hc : Surface.Sphere.Lift.Branch s π v (b ∘ τ) p :=
    ⟨hb.1.comp ht, hb.2.1, (hb.2.2.comp_tendsto ht.continuousAt).trans hv.symm⟩
  have ha : ContDiffAt ℝ ∞ b (τ p) := hb.1.contDiffAt.restrict_scalars ℝ
  rw [traceOn_at hl hc, traceOn_at hl hb]
  exact form_pull (F := F ∘ b) (H := H ∘ b) (f := f ∘ b)
    (ht.differentiableAt.restrictScalars ℝ) ((hH.comp _ ha).differentiableAt (by simp))
    ((hf.comp _ ha).differentiableAt (by simp))

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
