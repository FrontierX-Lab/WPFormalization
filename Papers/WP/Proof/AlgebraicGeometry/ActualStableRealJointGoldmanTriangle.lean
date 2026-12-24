import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanStokes

/-! Transport of a trace integral under the affine period action recovers the cup cocycle. -/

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



def move (p : PSL2) (X : Mat) (a : ℝ → Mat) (t : ℝ) := X + act p (a t)

theorem move_line (p : PSL2) (X Y : Mat) {a b : ℝ → Mat}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (h₀ : b 0 = 0) :
    line (move p X a) (move p Y b) = trace X (act p (b 1)) + line a b := by
  let A := LinearMap.toContinuousLinearMap (act p)
  let B := (dot X).comp A
  have hd (t : ℝ) : HasDerivAt b (deriv b t) t :=
    (hb.differentiable (by simp) t).hasDerivAt
  have he (t : ℝ) : deriv (move p Y b) t = act p (deriv b t) :=
    ((A.hasFDerivAt.comp_hasDerivAt t (hd t)).const_add Y).deriv
  have hf : (fun t => trace (move p X a t) (deriv (move p Y b) t)) =
      fun t => B (deriv b t) + trace (a t) (deriv b t) := by
    funext t
    rw [he,move,trace_comm,trace_add,trace_act,trace_comm _ X,trace_comm (deriv b t)]
    rfl
  have hc : Continuous (deriv b) := hb.continuous_deriv (by simp)
  have h₁ : IntervalIntegrable (fun t => B (deriv b t)) volume 0 1 :=
    (B.continuous.comp hc).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => trace (a t) (deriv b t)) volume 0 1 :=
    ((dot.continuous.comp ha.continuous).clm_apply hc).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => B.hasFDerivAt.comp_hasDerivAt t (hd t)) h₁
  rw [line,hf,intervalIntegral.integral_add h₁ h₂,hh,Function.comp_apply,
    Function.comp_apply,h₀,map_zero,sub_zero]
  rfl

def pathData (ρ : Raw) (U : Co) (a : Word → ℝ → Mat)
    (B : Word → Word → Square → Mat) : Prop :=
  (∀ g, ContDiff ℝ ∞ (a g) ∧ a g 0 = 0 ∧ a g 1 = U g) ∧
  ∀ g k, ContDiff ℝ ∞ (B g k) ∧
    (B g k ∘ fun t => (t,0)) = a g ∧
    (B g k ∘ fun t => (1,t)) = move (ρ.val.hom g) (U g) (a k) ∧
    (B g k ∘ fun t => (t,1)) = a (g*k) ∧
    (B g k ∘ fun t => (0,t)) = 0

variable {ρ : BorderedWP.MarkedRepresentation P L} {U T : Deck G.val → Mat}
    {a b : Deck G.val → ℝ → Mat} {B H : Deck G.val → Deck G.val → Square → Mat}

theorem triangle (hu : pathData ρ U a B) (ht : pathData ρ T b H) (g k : Word) :
    surface (B g k) (H g k) =
      cup ρ U T g k + diff (fun c => line (a c) (b c)) g k := by
  obtain ⟨hg,h₁,h₂,h₃,h₄⟩ := hu.2 g k
  obtain ⟨hh,h₅,h₆,h₇,h₈⟩ := ht.2 g k
  have hz : line 0 0 = 0 := by simp [line,trace]
  rw [stokes hg hh,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hz,
    move_line _ _ _ (hu.1 k).1 (ht.1 k).1 (ht.1 k).2.1,(ht.1 k).2.2,cup,diff]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
