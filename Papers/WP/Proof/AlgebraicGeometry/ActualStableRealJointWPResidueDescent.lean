import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueBranch

/-! The trace form is independent of the branch on every fibre chart. -/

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

def liftsForm (s : Set ℂ) (π : ℂ → M) (F H : ℂ → Mat) (f : ℂ → ℝ) : Prop :=
  ∀ (v : ℂ → M) (b c : ℂ → ℂ) p, Surface.Sphere.Lift.Branch s π v b p →
    Surface.Sphere.Lift.Branch s π v c p →
    traceForm (F ∘ b) (H ∘ b) (f ∘ b) p = traceForm (F ∘ c) (H ∘ c) (f ∘ c) p

theorem form_descends (hd : Surface.Sphere.Lift.Sheets s δ l)
    (hl : ∀ y w, π y = π w → l y = l w)
    (hH : ∀ w ∈ s, ContDiffAt ℝ ∞ H w) (hf : ∀ w ∈ s, ContDiffAt ℝ ∞ f w)
    (h₁ : ∀ a w, w ∈ s → F (δ a w) = U a + act (ρ.val.hom a) (F w))
    (h₂ : ∀ a w, w ∈ s → H (δ a w) = W a + act (ρ.val.hom a) (H w))
    (h₃ : ∀ a w, w ∈ s → f (δ a w) = traceJump ρ U z a (H w) + f w) :
    liftsForm s π F H f := by
  intro v b c p hb hc
  obtain ⟨a, ha⟩ := hd.branch_change hl hc hb
  have ht : ContDiffAt ℝ ∞ c p := hc.1.contDiffAt.restrict_scalars ℝ
  apply form_change (a := a) (U := U) (W := W) (ρ := ρ) (z := z)
  · exact ((hH _ hc.2.1).comp p ht).differentiableAt (by simp)
  · exact ((hf _ hc.2.1).comp p ht).differentiableAt (by simp)
  · exact (congrArg F ha.self_of_nhds).trans (h₁ a _ hc.2.1)
  · filter_upwards [ha, hc.near hd.openSet] with w hw hw'
    exact (congrArg H hw).trans (h₂ a _ hw'.2.1)
  filter_upwards [ha, hc.near hd.openSet] with w hw hw'
  exact (congrArg f hw).trans (h₃ a _ hw'.2.1)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
