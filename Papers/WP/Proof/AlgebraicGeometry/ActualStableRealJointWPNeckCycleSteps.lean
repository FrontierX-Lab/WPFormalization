import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleAction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFree

/-! Every integer iterate of the positive generator ends at that many real twists. -/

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


namespace Drop.Cycles
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ h
local notation "P₀" => actualWPPeripheral g (n+1) h₁
local notation "R₀" => actualWPReference g (n+1) h₁
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)

local notation "π₀" => forgetMarking (P₀) 0
local notation "Q₀" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "S₀" t:max =>
  Set.ofPred (fun y : U₀ => pairMoment 0 (Fin.succ t) y < turnRadius ^ 2 / 2)


variable (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
local notation "hneq" => Ne.symm (Fin.succ_ne_zero t)

include hs in
theorem integer_project (x : X₀) (n : ℤ) : π₀ ((Q₀ t) n x) = π₀ x := by
  have hc := (pairTurn_periodic h₁ hs hneq x).zsmul n 0
  simpa only [zsmul_eq_mul,mul_one,zero_add,pairTurn_zero h₁ hs hneq] using hc

include hs in
theorem generator_steps {m : ℝ → X₀} (hm : Continuous m)
    (hs' : ∀ a, π₀ (m a) ∈ S₀ t) (hp : Function.Periodic (π₀ ∘ m) (1 : ℝ))
    (he : m 1 = (Q₀ t) 1 (m 0)) (n : ℤ) : m n = (Q₀ t) n (m 0) := by
  have hc : Continuous (fun a => (Q₀ t) 1 (m a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact (turn_continuous h hs t (hs' a) 1).comp
      (f := fun b => ((1 : ℝ),m b)) (continuous_const.prodMk hm).continuousAt
  have heq : (fun a => m (a + 1)) = fun a => (Q₀ t) 1 (m a) := by
    apply same_lift (marked_cover h t) (continuous_forgetMarking _ _)
      (hm.comp (continuous_id.add continuous_const)) hc
    · exact fun a => hs' _
    · intro a
      refine (hp a).trans ?_
      change π₀ (m a) = _
      simpa only [Int.cast_one] using (integer_project h hs t (m a) 1).symm
    change m (0 + 1) = _
    rwa [zero_add]
  have hu : Function.Periodic (fun a => (Q₀ t) (-a) (m a)) 1 := by
    intro a
    have hi : m (a + 1) = (Q₀ t) 1 (m a) := congrFun heq a
    simp only [hi,← pairTurn_add h₁ hs hneq]
    rw [show (1 : ℝ) + -(a+1) = -a by ring]
  have hv := hu.zsmul n 0
  simp only [zsmul_eq_mul,mul_one,zero_add,neg_zero,pairTurn_zero h₁ hs hneq] at hv
  rw [← hv,← pairTurn_add h₁ hs hneq,neg_add_cancel,pairTurn_zero h₁ hs hneq]

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
