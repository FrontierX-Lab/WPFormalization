import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDisk

/-! A hyperbolic deck displacement forces escape from smaller discs missing one mark. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

theorem waist_disk_spread (d : Γ) (hd : 2 < |Matrix.trace d.val.val|)
    {r : ℝ} {a b : ℂ} (ha : a ∈ ball (0 : ℂ) r) (hb : b ∈ ball (0 : ℂ) r)
    (hab : a ≠ b) (f : ℂ → FilledPoint Γ)
    (hf : ∀ w ∈ closedBall (0 : ℂ) (2 * r), ContinuousAt f w)
    (hi : InjOn f (closedBall (0 : ℂ) (2 * r)))
    (hm : ∀ w ∈ closedBall (0 : ℂ) (2 * r), f w ∉ range (oldPoint Γ) → w = a ∨ w = b)
    {z : ℍ} {ε : ℝ} (hz : (d : SL₂) • z ∈ ball z ε) (X : ℍ → ℂ)
    (he : ∀ w ∈ ball z ε, f (X w) = oldPoint Γ (π₀ w)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) r) :
    ∃ w ∈ ball z ε, max (dist q a) (dist q b) / 2 < dist (X w) q := by
  let D := max (dist q a) (dist q b)
  have hp : 0 < D := by
    by_cases h : q = a
    · exact lt_of_lt_of_le (dist_pos.mpr (h ▸ hab : q ≠ b)) (le_max_right _ _)
    exact lt_of_lt_of_le (dist_pos.mpr h) (le_max_left _ _)
  have hl : D < r + r := max_lt
    (lt_of_le_of_lt (dist_triangle q 0 a)
      (add_lt_add (mem_ball.mp hq) ((dist_comm _ _).trans_lt (mem_ball.mp ha))))
    (lt_of_le_of_lt (dist_triangle q 0 b)
      (add_lt_add (mem_ball.mp hq) ((dist_comm _ _).trans_lt (mem_ball.mp hb))))
  have hs {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) (D / 2)) :
      u + q ∈ closedBall (0 : ℂ) (2 * r) := by
    simp only [mem_closedBall,dist_zero_right] at hu ⊢
    have ht : ‖q‖ < r := by simpa using hq
    linarith [norm_add_le u q]
  have hn {u v : ℂ} (hu : u ∈ closedBall (0 : ℂ) (D / 2))
      (hv : v ∈ closedBall (0 : ℂ) (D / 2)) (h : u + q = a) (h' : v + q = b) : False := by
    have ht : D ≤ D / 2 := by
      change max (dist q a) (dist q b) ≤ D / 2
      apply max_le
      · rw [dist_comm,← h,dist_add_self_left]
        simpa using hu
      rw [dist_comm,← h',dist_add_self_left]
      simpa using hv
    linarith
  by_contra! h
  refine no_hyperbolic_disk Γ d hd (half_pos hp) (fun u => f (u + q))
    (fun u hu => (hf _ (hs hu)).comp (f := fun v => v + q) (by fun_prop))
    (fun _ hu _ hv eq => add_right_cancel (hi (hs hu) (hs hv) eq)) ?_ hz ?_
  · intro u hu v hv h₁ h₂
    rcases hm _ (hs hu) h₁ with h₃|h₃ <;> rcases hm _ (hs hv) h₂ with h₄|h₄
    · rw [h₃,h₄]
    · exact (hn hu hv h₃ h₄).elim
    · exact (hn hv hu h₄ h₃).elim
    rw [h₃,h₄]
  intro w hw
  refine ⟨X w - q,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact h w hw
  simpa using he w hw

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
