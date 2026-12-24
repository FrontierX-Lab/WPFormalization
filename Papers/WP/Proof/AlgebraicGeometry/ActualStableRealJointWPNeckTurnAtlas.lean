import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnWindow

/-! Data for a locally finite invariant one-form in normalized turns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

def Active (p q : Fin n) (x : X₀) : Prop :=
  pairMoment p q (forgetMarking (P₀) 0 x) < turnRadius ^ 2 / 2

structure TurnAtlas (p q : Fin n) where
  Index : Type
  f : Index → X₀ → ℝ
  w : Index → X₀ → ℝ
  nonneg : ∀ i x, 0 ≤ w i x
  finite : ∀ x, Active h p q x → ∃ S : Finset Index, ∀ᶠ y in 𝓝 x,
    ∀ i, i ∉ S → w i y = 0 ∨ f i y ∉ Icc (-1) 1
  total : ∀ x, Active h p q x → ∑' i, w i x * turnWindow (f i x) = 1
  invariant : ∀ i t x, w i (pairTurn h p q t x) = w i x
  shift : ∀ i x, w i x ≠ 0 → ∀ t, f i (pairTurn h p q t x) = f i x + t
  period : ∃ e : Equiv.Perm Index, ∀ i x, w (e i) x = w i x ∧ f (e i) x = f i x - 1
  marking : ∀ b : B₀, ∃ e : Equiv.Perm Index, ∀ i x,
    w i (move (P₀) 0 C₀ b x) = w (e i) x ∧ f i (move (P₀) 0 C₀ b x) = f (e i) x
  regular : ∀ i (m : V → X₀) x, Represented m x → Active h p q (m x) →
    ContDiffAt ℝ 1 (w i ∘ m) x ∧ ContDiffAt ℝ 1 (f i ∘ m) x
  smooth : ∀ i {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → Raw) x, AnalyticTraces u x → Active h p q (toMarkedClass (u x)) →
    ContDiffAt ℝ ∞ (w i ∘ toMarkedClass ∘ u) x ∧ ContDiffAt ℝ ∞ (f i ∘ toMarkedClass ∘ u) x

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
