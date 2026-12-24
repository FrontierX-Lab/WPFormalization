import Papers.WP.Proof.Geometry.Classical.ProperBallGHPSelfContinuity
import Papers.WP.Proof.Geometry.Classical.FiniteRootedGP
import Papers.WP.Proof.Geometry.CompactGHPQuotient
import Papers.WP.Proof.Geometry.CompactMeasuredComparison
import Papers.WP.Proof.Geometry.CompactGHPMetric.Symmetry
import Papers.WP.Proof.Geometry.CompactGHPMetric.Triangle
import Mathlib.Topology.Order.LeftRight

/-! Own right-continuity of the two ORIGINAL proper closed-ball costs.
No old proper-cost consumer, quotient-at-infinity or model is imported. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.ProperCosts
open Set Filter
open scoped Topology NNReal

variable {A : Type*} (d : A → A → ℝ)

theorem abs_cost_sub_le
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (a b a' b' : A) : |d a b - d a' b'| ≤ d a a' + d b b' := by
  have h1 := htri a a' b
  have h2 := htri a' b' b
  have h3 := htri a' a b'
  have h4 := htri a b b'
  have hs1 := hsym a' a
  have hs2 := hsym b' b
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_cost_of_self {T : Type*} (l : Filter T) (u v : T → A) (a b : A)
    (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hu : Tendsto (fun t => d (u t) a) l (𝓝 0))
    (hv : Tendsto (fun t => d (v t) b) l (𝓝 0)) :
    Tendsto (fun t => d (u t) (v t)) l (𝓝 (d a b)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g := fun t => d (u t) a + d (v t) b) (fun _ => dist_nonneg)
    (fun t => by
      rw [Real.dist_eq]
      exact abs_cost_sub_le d hsym htri (u t) (v t) a b)
  simpa only [zero_add] using hu.add hv

theorem ghp_self_zero (X : CompactPointedMeasured) :
    compactGHP X.toPointedMeasured X.toPointedMeasured = 0 :=
  (Classical.compact_finite_rooted_ghp X X X).2.2.2.mpr
    (CompactGHPQuotient.measured_isometry_refl X)

theorem self_ghp_tendsto_zero (X : ProperPointedMeasured) (r : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => compactGHP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace X.toPointedMeasured r))
      (𝓝[Ici r] r) (𝓝 0) := by
  have h := Classical.proper_closed_ball_self_ghp_right_continuous X r
  change Tendsto _ (𝓝[Ici r] r)
    (𝓝 (compactGHP (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r))) at h
  have h0 := ghp_self_zero (X.closedBall r)
  change compactGHP (closedBallSpace X.toPointedMeasured r)
    (closedBallSpace X.toPointedMeasured r) = 0 at h0
  rw [h0] at h
  exact h

theorem self_gp_tendsto_zero (X : ProperPointedMeasured) (r : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => compactGP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace X.toPointedMeasured r))
      (𝓝[Ici r] r) (𝓝 0) := by
  apply squeeze_zero
    (fun s => CompactMeasuredComparison.compactGP_nonneg (X.closedBall s) (X.closedBall r))
    (fun s => CompactMeasuredComparison.compactGP_le_compactGHP (X.closedBall s)
      (X.closedBall r))
  exact self_ghp_tendsto_zero X r

theorem ball_ghp_right_continuous (X Y : ProperPointedMeasured) (r : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => compactGHP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace Y.toPointedMeasured s))
      (Ici r) r := by
  exact tendsto_cost_of_self
    (fun A B : CompactPointedMeasured => compactGHP A.toPointedMeasured B.toPointedMeasured)
    (𝓝[Ici r] r) (fun s => X.closedBall s) (fun s => Y.closedBall s)
    (X.closedBall r) (Y.closedBall r)
    (fun A B => (Classical.compact_finite_rooted_ghp A B A).2.1)
    (fun A B C => (Classical.compact_finite_rooted_ghp A B C).2.2.1)
    (self_ghp_tendsto_zero X r) (self_ghp_tendsto_zero Y r)

theorem ball_gp_right_continuous (X Y : ProperPointedMeasured) (r : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => compactGP
      (closedBallSpace X.toPointedMeasured s) (closedBallSpace Y.toPointedMeasured s))
      (Ici r) r := by
  exact tendsto_cost_of_self
    (fun A B : CompactPointedMeasured => compactGP A.toPointedMeasured B.toPointedMeasured)
    (𝓝[Ici r] r) (fun s => X.closedBall s) (fun s => Y.closedBall s)
    (X.closedBall r) (Y.closedBall r)
    compact_gp_symm compact_gp_triangle
    (self_gp_tendsto_zero X r) (self_gp_tendsto_zero Y r)

end WP.V5.MeasuredGeometry.ProperCosts
