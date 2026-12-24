import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseDerivative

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
variable {S : Finset (TurnAtlas.Index T)}

theorem edge_sum (he : T.inBand S (m x)) (hm : Represented m x)
    (ha : Active h p q (m x)) (v : V) :
    ∑ i ∈ S, T.trail m x v i = ∑ i ∈ S, T.lead m x v i := by
  obtain ⟨e,hs⟩ := T.period
  have h (i : I) : T.lead m x v (e i) = T.trail m x v i := by
    have hf : T.f (e i) ∘ m = fun y => T.f i (m y) - 1 := funext fun y => (hs i (m y)).2
    have hd := ((T.regular i m x hm ha).2.differentiableAt one_ne_zero).hasFDerivAt
    have hu : fderiv ℝ (fun y => T.f i (m y) - 1) x = fderiv ℝ (T.f i ∘ m) x :=
      (hd.sub_const 1).fderiv
    rw [lead,trail,hf,hu,(hs i (m x)).1,(hs i (m x)).2]
  have hv := e.tsum_eq (T.lead m x v)
  simp_rw [h] at hv
  rw [tsum_eq_sum (s := S) (fun i hi => (T.edges_off he v i hi).2),
    tsum_eq_sum (s := S) (fun i hi => (T.edges_off he v i hi).1)] at hv
  exact hv

theorem edge_cancel (he : T.inBand S (m x)) (hm : Represented m x)
    (ha : Active h p q (m x)) (v : V) :
    ∑ i ∈ S, T.w i (m x) * deriv turnWindow (T.f i (m x)) *
      fderiv ℝ (T.f i ∘ m) x v = 0 := by
  simp_rw [turnWindow_deriv,mul_sub,sub_mul]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (T.edge_sum he hm ha v).symm

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
