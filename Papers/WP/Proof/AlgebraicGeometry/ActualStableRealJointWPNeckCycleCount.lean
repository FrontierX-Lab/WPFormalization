import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleSteps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFree

/-! Marked lifts identify the exact number of twists in a free homotopy. -/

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
theorem twist_count (q : ℝ × ℝ → U₀) (hq : Continuous q) (ha : ∀ z, q z ∈ S₀ t)
    (hb : ∀ s, q (s, 1) = q (s, 0)) (m : ℝ → X₀) (hm : Continuous m)
    (hm' : m 1 = (Q₀ t) 1 (m 0)) (hp : Function.Periodic (π₀ ∘ m) (1 : ℝ))
    (ha' : ∀ a, π₀ (m a) ∈ S₀ t)
    (d : ℤ) (h₀ : ∀ a, q (0, a) = π₀ (m (d * a)))
    (b : X₀) (k : ℝ) (h₁' : ∀ a, q (1, a) = π₀ ((Q₀ t) (k * a) b)) :
    (d : ℝ) = k := by
  have h₀' : ∀ a, π₀ (m (d * a)) = q (0, a) := fun a => (h₀ a).symm
  have he : m (d * 1) = (Q₀ t) d (m (d * 0)) := by
    rw [mul_one,mul_zero,generator_steps h hs t hm ha' hp hm']
  have hc (x : X₀) (hx : π₀ x ∈ S₀ t) : ContinuousAt ((Q₀ t) d) x :=
    (turn_continuous h hs t hx d).comp (f := fun y => ((d : ℝ),y))
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨r,hr,hr',hr''⟩ := lift_cycle (marked_cover h t)
    (continuous_forgetMarking _ _) q hq ha hb _ hc (fun x _ => integer_project h hs t x d)
    (fun a => m (d * a)) (hm.comp (continuous_const.mul continuous_id)) h₀' he
  have hxb : π₀ (r 0) = π₀ b := by rw [hr',h₁',mul_zero,pairTurn_zero h₁ hs hneq]
  have hx : π₀ (r 0) ∈ S₀ t := by rw [hr']; exact ha _
  have hc' : Continuous (fun a : ℝ => (Q₀ t) (k * a) (r 0)) :=
    continuous_iff_continuousAt.mpr fun a =>
      (turn_continuous h hs t hx (k*a)).comp (f := fun s : ℝ => (k*s,r 0))
        ((continuous_const.mul continuous_id).prodMk continuous_const).continuousAt
  have hh : r = (fun a : ℝ => (Q₀ t) (k*a) (r 0)) := by
    refine same_lift (marked_cover h t) (continuous_forgetMarking _ _) hr hc' ?_ ?_ ?_
    · intro a
      rw [hr']
      exact ha _
    · intro a
      obtain ⟨g,hg⟩ := (C₀).orbit_fibres _ _ |>.mp hxb
      rw [hr',h₁',← hg]
      symm
      exact (C₀).orbit_fibres _ _ |>.mpr ⟨g,pairTurn_marking h₁ hs hneq C₀ g _ _⟩
    rw [mul_zero,pairTurn_zero h₁ hs hneq]
  apply turn_injective h hs t hx
  exact hr''.symm.trans (by simpa only [mul_one] using congrFun hh 1)

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
