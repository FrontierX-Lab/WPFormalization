import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrameMixed

/-! A frame variation computes the adjoint-valued deformation differential. -/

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


variable {A : ℝ × ℂ → Mat} {z : ℂ} {Z : ℂ → Mat} {Y : ℝ → Mat}

theorem moving_frame (h : ContDiffAt ℝ ∞ A (0, z)) (w : ℂ)
    (hZ : DifferentiableAt ℝ Z z) (hY : DifferentiableAt ℝ Y 0)
    (ht : ∀ᶠ y in 𝓝 z, slice A (1, 0) (0, y) = Z y * A (0, y))
    (hy : ∀ᶠ t in 𝓝 (0 : ℝ), slice A (0, w) (t, z) = A (t, z) * Y t) :
    fderiv ℝ Z z w * A (0, z) = A (0, z) * fderiv ℝ Y 0 1 := by
  let B := fun y => A (0, y)
  let C := fun t => A (t, z)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have hB := hd.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id z))
  have hC := hd.comp (0 : ℝ)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) z _))
  have h₁ : fderiv ℝ B z w = B z * Y 0 :=
    (congrArg (fun L : ℂ →L[ℝ] Mat => L w) hB.fderiv).trans hy.self_of_nhds
  have h₂ : fderiv ℝ C 0 1 = Z z * C 0 :=
    (congrArg (fun L : ℝ →L[ℝ] Mat => L 1) hC.fderiv).trans ht.self_of_nhds
  have h₃ : (fun y => slice A (1, 0) (0, y)) =ᶠ[𝓝 z] fun y => Z y * B y := ht
  have h₄ : (fun t => slice A (0, w) (t, z)) =ᶠ[𝓝 0] fun t => C t * Y t := hy
  have k := mixed_frame h w
  have hdB : DifferentiableAt ℝ B z := hB.differentiableAt
  have hdC : DifferentiableAt ℝ C 0 := hC.differentiableAt
  rw [h₃.fderiv_eq,h₄.fderiv_eq,matrix_derivative hZ hdB,matrix_derivative hdC hY,
    h₁,h₂,mul_assoc,add_comm (C 0 * _)] at k
  exact add_left_cancel k

theorem moving_adjoint (h : ContDiffAt ℝ ∞ A (0, z)) (w : ℂ)
    (hZ : DifferentiableAt ℝ Z z) (hY : DifferentiableAt ℝ Y 0)
    (ht : ∀ᶠ y in 𝓝 z, slice A (1, 0) (0, y) = Z y * A (0, y))
    (hy : ∀ᶠ t in 𝓝 (0 : ℝ), slice A (0, w) (t, z) = A (t, z) * Y t)
    (m : SL₂) (hm : A (0, z) = m.val) :
    fderiv ℝ Z z w = act (proj m) (fderiv ℝ Y 0 1) := by
  have h₀ := moving_frame h w hZ hY ht hy
  rw [hm,← act_right] at h₀
  have he := congrArg (fun X : Mat => X * (m⁻¹).val) h₀
  simpa only [mul_assoc,mul_inv,mul_one] using he
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
