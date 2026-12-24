import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanHorizontal

/-! Differentiating a moving trivialization in the base and fibre orders. -/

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



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℂ → E} {p : ℂ} {s : ℝ}

def spatial (F : ℝ × ℂ → E) (p w : ℂ) (t : ℝ) := fderiv ℝ F (t, p) (0, w)

def temporal (F : ℝ × ℂ → E) (p : ℂ) := fderiv ℝ F (0, p) (1, 0)

theorem time_derivative (h : DifferentiableAt ℝ F (0, p)) :
    HasDerivAt (fun t => F (t, p)) (temporal F p) 0 :=
  (h.hasFDerivAt.comp (0 : ℝ)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) p _))).hasDerivAt

theorem space_derivative (h : DifferentiableAt ℝ F (s, p)) (w : ℂ) :
    HasDerivAt (fun r : ℝ => F (s, p + r • w)) (spatial F p w s) 0 := by
  let C := fun r : ℝ => (s, p + r • w)
  have hc : HasDerivAt C (0, w) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p)
  have hd : DifferentiableAt ℝ F (C 0) := by simpa [C] using h
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [show C 0 = (s, p) by simp [C]] at he
  exact he

theorem space_initial {r : ℂ → E} (h : DifferentiableAt ℝ F (0, p))
    (he : ∀ᶠ y in 𝓝 p, F (0, y) = r y) (w : ℂ) :
    spatial F p w 0 = fderiv ℝ r p w := by
  have hd := h.hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk (hasFDerivAt_id p))
  exact (congrArg (fun L : ℂ →L[ℝ] E => L w) (hd.congr_of_eventuallyEq
    (he.mono fun _ hy => hy.symm)).fderiv).symm

theorem space_time (h : ContDiffAt ℝ ∞ F (0, p)) (w : ℂ) :
    HasDerivAt (spatial F p w) (fderiv ℝ (temporal F) p w) 0 := by
  have hf := (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have ht := ((ContinuousLinearMap.apply ℝ E (1, (0 : ℂ))).hasFDerivAt.comp _ hf.hasFDerivAt)
  have hu := ht.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk (hasFDerivAt_id p))
  have hy := ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), w)).hasFDerivAt.comp _ hf.hasFDerivAt)
  have hv := hy.comp (0 : ℝ) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) p _))
  have he : fderiv ℝ (temporal F) p w = fderiv ℝ (fderiv ℝ F) (0, p) (1, 0) (0, w) :=
    (congrArg (fun L : ℂ →L[ℝ] E => L w) hu.fderiv).trans
      ((h.isSymmSndFDerivAt (by simp)).eq _ _)
  rw [he]
  exact hv.hasDerivAt
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
