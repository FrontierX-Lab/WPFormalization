import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseRead

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}

variable {c : ℝ → RealModel (WP.dimension g n)}
    {τ : RealModel (WP.dimension g n)}
    (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), m (c t) = pairTurn h p q t (m x))

include h₀ hd he

theorem angular_unit (hm : Represented m x) (ha : Active h p q (m x)) :
    T.angular m x ![τ] = 1 := by
  obtain ⟨S,hS⟩ := T.finite _ ha
  have hs : T.inBand S (m x) := hS.self_of_nhds
  rw [T.angular_sum hs,ContinuousAlternatingMap.sum_apply]
  simp_rw [T.arm_speed h₀ hd he hm ha]
  exact T.rho_sum hs ha

theorem angular_horizontal (hm : Represented m x) (hc : ContinuousAt m x)
    (ha : ∀ᶠ y in 𝓝 x, Active h p q (m y)) (v : V) :
    T.horizontalForm m x ![τ, v] = 0 := by
  obtain ⟨S,hS⟩ := T.local_sum hc ha.self_of_nhds
  have hs := hS.self_of_nhds
  have hx := ha.self_of_nhds
  rw [T.horizontal_sum hs, ContinuousAlternatingMap.sum_apply]
  simp_rw [T.bend_speed h₀ hd he hm hx]
  rw [Finset.sum_sub_distrib,T.edge_cancel hs hm hx,T.total_derivative hm ha hS,sub_zero]

theorem lifted_turn (hm : Represented m x) (hc : ContinuousAt m x)
    (ha : ∀ᶠ y in 𝓝 x, Active h p q (m y)) :
    T.angular m x ![τ] = 1 ∧ ∀ v, T.horizontalForm m x ![τ, v] = 0 :=
  ⟨T.angular_unit h₀ hd he hm ha.self_of_nhds,T.angular_horizontal h₀ hd he hm hc ha⟩

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
