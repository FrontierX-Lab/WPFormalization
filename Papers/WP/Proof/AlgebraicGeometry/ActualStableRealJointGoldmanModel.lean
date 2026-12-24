import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurn

/-! Explicit Maurer–Cartan form of an upper-half-plane frame. -/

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


theorem product_jet {A B : ℝ → Mat} {X Y : Mat}
    (hA : HasDerivAt A X 0) (hB : HasDerivAt B Y 0) :
    HasDerivAt (fun t => A t * B t) (A 0 * Y + X * B 0) 0 := by
  rw [add_comm]
  exact (matrixProduct.hasFDerivAt.comp_hasDerivAt 0 hA).clm_apply hB

def model (x s θ : ℝ) := triangular x s * turn θ

def modelConnection (s θ u v w : ℝ) :=
  sl (phase θ * ((v : ℂ) / s - Complex.I * (u / (2 * s ^ 2) : ℝ))) (u / (2 * s ^ 2) + w)

theorem model_identity (x s θ u v w : ℝ) :
    triangular x s * (turn θ * sl 0 w) +
      triangular x s * triangularForm s u v * turn θ =
      model x s θ * modelConnection s θ u v w := by
  rw [triangularForm,mul_assoc _ _ (turn θ),turn_product,add_comm,← mul_add,
    ← mul_add,sl_add,add_zero,model,modelConnection,mul_assoc]

theorem model_derivative {x s θ : ℝ → ℝ} {u v w : ℝ}
    (hx : HasDerivAt x u 0) (hs : HasDerivAt s v 0) (hn : s 0 ≠ 0)
    (ht : HasDerivAt θ w 0) :
    HasDerivAt (fun t => model (x t) (s t) (θ t))
      (model (x 0) (s 0) (θ 0) * modelConnection (s 0) (θ 0) u v w) 0 := by
  rw [← model_identity]
  exact product_jet (triangular_derivative hx hs hn) (turn_derivative ht)

theorem model_germ {A : ℝ × ℂ → SL₂} {t : ℝ} {z w : ℂ}
    {x s θ : ℝ → ℝ} {a b c : ℝ}
    (ha : DifferentiableAt ℝ (mat A) (t, z)) (M : Mat)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), mat A (t, z + r • w) = M * model (x r) (s r) (θ r))
    (hx : HasDerivAt x a 0) (hs : HasDerivAt s b 0) (hn : s 0 ≠ 0)
    (ht : HasDerivAt θ c 0) :
    connection A z w t = modelConnection (s 0) (θ 0) a b c := by
  have h₁ := product_jet (hasDerivAt_const (0 : ℝ) M) (model_derivative hx hs hn ht)
  have h₂ := h₁.congr_of_eventuallyEq he
  have h₃ := he.self_of_nhds
  simp only [zero_smul,add_zero] at h₃
  let C := fun r : ℝ => (t, z + r • w)
  have hc : HasDerivAt C (0, w) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z)
  have hd : DifferentiableAt ℝ (mat A) (C 0) := by simpa [C] using ha
  have hq := (hd.hasFDerivAt.comp_hasDerivAt 0 hc).unique h₂
  simp only [C,zero_smul,add_zero,zero_mul,← mul_assoc,← h₃] at hq
  rw [connection,slice,hq,mat,← mul_assoc,inv_mul,one_mul]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
