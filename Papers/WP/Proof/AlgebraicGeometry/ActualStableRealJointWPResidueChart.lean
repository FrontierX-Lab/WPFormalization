import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueDescent

/-! Intrinsic chart readings of the corrected form and their oriented curls. -/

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

def traceOn (s : Set ℂ) (π v : ℂ → M) (F H : ℂ → Mat) (f : ℂ → ℝ) (p : ℂ) :
    ℂ →L[ℝ] ℝ := by
  classical
  exact if h : ∃ b, Surface.Sphere.Lift.Branch s π v b p then
    traceForm (F ∘ h.choose) (H ∘ h.choose) (f ∘ h.choose) p else 0

theorem traceOn_at (hl : liftsForm s π F H f) (hb : Surface.Sphere.Lift.Branch s π v b p) :
    traceOn s π v F H f p = traceForm (F ∘ b) (H ∘ b) (f ∘ b) p := by
  have h : ∃ b, Surface.Sphere.Lift.Branch s π v b p := ⟨_, hb⟩
  rw [traceOn, dite_eq_left h]
  exact hl _ _ _ _ h.choose_spec hb

theorem traceOn_read (hl : liftsForm s π F H f) (ho : IsOpen s)
    (hb : Surface.Sphere.Lift.Branch s π v b p)
    (hF : ContDiffAt ℝ ∞ F (b p)) (hH : ContDiffAt ℝ ∞ H (b p)) (hf : ContDiffAt ℝ ∞ f (b p)) :
    ContDiffAt ℝ ∞ (traceOn s π v F H f) p ∧
      Plane.curl (traceOn s π v F H f) p =
        traceWedge (fderiv ℝ (F ∘ b) p) (fderiv ℝ (H ∘ b) p) := by
  have he : traceOn s π v F H f =ᶠ[𝓝 p] traceForm (F ∘ b) (H ∘ b) (f ∘ b) :=
    (hb.near ho).mono fun _ h => traceOn_at hl h
  have ht : ContDiffAt ℝ ∞ b p := hb.1.contDiffAt.restrict_scalars ℝ
  have h₁ := hF.comp p ht
  have h₂ := hH.comp p ht
  have h₃ := hf.comp p ht
  refine ⟨(traceForm_smooth h₁ h₂ h₃).congr_of_eventuallyEq he, ?_⟩
  have hw (w : ℂ) :
      (fun y => traceOn s π v F H f y w) =ᶠ[𝓝 p]
        (fun y => traceForm (F ∘ b) (H ∘ b) (f ∘ b) y w) :=
    he.mono fun _ h => congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h
  rw [← traceForm_curl h₁ h₂ h₃]
  unfold Plane.curl dir
  rw [(hw Complex.I).fderiv_eq (𝕜 := ℝ), (hw 1).fderiv_eq (𝕜 := ℝ)]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
