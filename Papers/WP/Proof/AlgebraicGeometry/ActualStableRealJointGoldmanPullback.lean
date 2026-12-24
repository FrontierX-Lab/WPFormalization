import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNormalize

/-! Pullback to a cell depends only on the differential. Singular cells carry zero flux. -/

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



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


variable {U : Set ℂ} {Ω : ℂ → ℂ →L[ℝ] Mat} {H : ℂ → Mat} {T : Square → ℂ}

theorem pullback_part (hd : ∀ y ∈ U, HasFDerivAt H (Ω y) y)
    (hs : ContDiff ℝ ∞ T) (ht : ∀ y, T y ∈ U) (w p : Square) :
    part (H ∘ T) w p = Ω (T p) (fderiv ℝ T p w) := by
  have h := (hd _ (ht p)).comp p (hs.differentiable (by simp) p).hasFDerivAt
  exact congrArg (fun L : Square →L[ℝ] Mat => L w) h.fderiv

def rankDrop (T : Square → ℂ) (p : Square) : Prop :=
  let L := fderiv ℝ T p
  (L e).re * (L j).im = (L e).im * (L j).re

theorem wedge (A B : ℂ →L[ℝ] Mat) (a b : ℂ) :
    trace (A a) (B b) - trace (A b) (B a) =
      (a.re * b.im - a.im * b.re) *
      (trace (A 1) (B Complex.I) - trace (A Complex.I) (B 1)) := by
  have hf (C : ℂ →L[ℝ] Mat) (z : ℂ) :
      C z = z.re • C 1 + z.im • C Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul]
  have hdot (x y : Mat) : trace x y = dot x y := rfl
  rw [hf A a, hf B b, hf A b, hf B a]
  simp only [hdot,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem zero_flux {K : ℂ → Mat} {Λ : ℂ → ℂ →L[ℝ] Mat}
    (h : ∀ y ∈ U, HasFDerivAt H (Ω y) y) (k : ∀ y ∈ U, HasFDerivAt K (Λ y) y)
    (hs : ContDiff ℝ ∞ T) (ht : ∀ y, T y ∈ U) {p : Square} (he : rankDrop T p) :
    flux (H ∘ T) (K ∘ T) p = 0 := by
  rw [flux,pullback_part h hs ht,pullback_part h hs ht,
    pullback_part k hs ht,pullback_part k hs ht,wedge,sub_eq_zero.mpr he,zero_mul]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
