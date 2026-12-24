import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistMean

/-! Quantitative winding expansion on half the tube, to every fixed order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

variable {L B : ℝ}
local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_log_remainder (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 (2 * r)))
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * r), f z ≠ 0)
    (hp : ∀ z ∈ ball (0 : ℂ) r, f (z + L) = f z)
    (hb : ∀ z ∈ ball (0 : ℂ) (2 * r), ‖deriv f z / f z‖ ≤ B) :
    ∃ (g : ℂ → ℂ) (k : ℤ), ContinuousOn g (ball 0 (2 * r)) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * r), Complex.exp (g z) = f z) ∧
      (∀ z ∈ ball (0 : ℂ) r, g (z + L) - g z = k * τ) ∧
      ∀ (n : ℕ) (d : ℝ), L < d → (2 * (n : ℝ) + 1) * d ≤ r / 2 →
        ∀ z ∈ ball (0 : ℂ) (r / 2),
          ‖deriv f z / f z - k * τ / L‖ ≤ 2 * B * (L / d) ^ n := by
  obtain ⟨G,k,hG,he,hk⟩ := waist_log_increment hr hL hs hf hn hp
  refine ⟨G,k,hG.continuousOn,fun z hz => (he z hz).1,hk,?_⟩
  intro n d hd hd' z hz
  let V := ball (0 : ℂ) (2 * r)
  let U := ball z ((2 * (n : ℝ) + 1) * d)
  have ha : U ⊆ ball (0 : ℂ) r := by
    intro u hu
    change dist u z < _ at hu
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle u z 0]
  have h₁ : U ⊆ V := ha.trans (ball_subset_ball (by linarith : r ≤ 2 * r))
  have h₂ (u : ℂ) (hu : u ∈ V) : ‖deriv G u‖ ≤ B := (he u hu).2.symm ▸ hb u hu
  have h₃ := waist_mean_bound hr hL hs hG k hk h₂
  have hz' : z ∈ V := ball_subset_ball (by linarith : r / 2 ≤ 2 * r) hz
  rw [← (he z hz').2]
  refine period_power (f := fun u => deriv G u - k * τ / L) n (hL.trans hd) hL hd
    (((hG.deriv isOpen_ball).mono h₁).sub_const _) ?_
    (fun y hy => waist_zero_mean hr hL hs hG k hk (ha hy))
  intro y hy
  rw [two_mul B]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ _ (h₁ hy)) h₃)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
