import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutClipped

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


open Holonomy.Goldman.Periods

theorem turn_cuff (i : I₀) (Q : Metric₀) (hQ : chartMetric F Q)
    {x : R₀} {m : R₀ → X₀} (h : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w)
    {a δ : ℝ} (hδ : 0 < δ) :
    let A := fderiv ℝ (coords F ∘ m) x
    let p := coords F (m x)
    let μ := cuff D i (m x) ^ 2 / 2
    let θ := connection i Q
    liouville (Ω + (extDeriv (fun y => correction a δ (waistMoment i y) • θ y)
      p).compContinuousLinearMap A) =
      factor a δ μ * liouville (Ω +
        correction a δ μ • (extDeriv θ p).compContinuousLinearMap A) := by
  intro A p μ θ
  obtain ⟨hs,hn,hi⟩ := metric_turn F hQ i
  have hp : p ∈ Set.range (coords F) := ⟨m x,rfl⟩
  have hm : μ = waistMoment i p := by
    have ht : p (ordered d₀ (.inl i)) = cuff D i (m x) := coords_cuff F _ _
    rw [waistMoment,ht]
  have hv := connection_density i (chart_open F) hp (turn_in_range F i) hs hn hi
    (a := a) hδ
  rw [pull_waist F h Ω he,hm]
  let W := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 2) A
  change liouville (W (waistForm d₀) + W _) = _ *
    liouville (W (waistForm d₀) + _ • W (extDeriv θ p))
  rw [← map_smul, ← map_add, ← map_add]
  change liouville ((_ + _ : Alt d₀ 2).compContinuousLinearMap A) = _ *
    liouville ((_ + _ : Alt d₀ 2).compContinuousLinearMap A)
  rw [liouville_pullback, liouville_pullback,hv]
  exact mul_left_comm _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
