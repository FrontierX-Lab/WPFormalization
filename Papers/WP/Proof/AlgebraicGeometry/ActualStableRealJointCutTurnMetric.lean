import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnChart

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d


open WP.V5.GenuineChildCut WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D 0)
local notation "d₀" => WP.dimension g n
local notation "R₀" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀


local notation "Gp" => MappingClass P (actualGeometricMarkingGroup P)
local notation "act" => move P 0 (actualBorderedInversePrecompositionAction P 0
    (actualGeometricMarkingGroup P))
local notation "Metric₀" => R₀ → R₀ →L[ℝ] R₀ →L[ℝ] ℝ

def chartMetric (Q : Metric₀) : Prop :=
  (∀ x : X₀, ContDiffAt ℝ ∞ Q (coords F x)) ∧
  (∀ x : X₀, ∀ v : R₀, v ≠ 0 → 0 < Q (coords F x) v v) ∧
  ∀ (b : Gp) (K : R₀ →L[ℝ] R₀), (∀ x, coords F ((act) b x) = K (coords F x)) →
    ∀ x : X₀, ∀ v w, Q (coords F ((act) b x)) (K v) (K w) = Q (coords F x) v w

theorem nonzero_turn (i : I₀) (x : X₀) : generatorAt i (coords F x) ≠ 0 := by
  have hc : 0 < coords F x (ordered d₀ (.inl i)) := by
    change 0 < (split g n (coords F x)).1 i
    rw [coords,MeasurableEquiv.apply_symm_apply]
    exact (F.chart x).property i
  intro he
  have ht := congrFun he (ordered d₀ (.inr i))
  simp [generatorAt_apply,twist,frame_apply,Pi.basisFun_apply,hc.ne'] at ht

theorem metric_turn {Q : Metric₀} (h : chartMetric F Q) (i : I₀) :
    (∀ y ∈ Set.range (coords F), ContDiffAt ℝ ∞ Q y) ∧
    (∀ y ∈ Set.range (coords F), 0 < Q y (generatorAt i y) (generatorAt i y)) ∧
    ∀ y ∈ Set.range (coords F), ∀ u v, Q (linearTurn (generatorAt i) 1 y)
      (linearTurn (generatorAt i) 1 u) (linearTurn (generatorAt i) 1 v) = Q y u v := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact h.1 x
  · rintro _ ⟨x,rfl⟩
    exact h.2.1 _ _ (nonzero_turn F i x)
  rintro _ ⟨x,rfl⟩ u v
  obtain ⟨b,hb⟩ := deck_turn F i
  rw [← hb]
  exact h.2.2 b _ hb x u v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
