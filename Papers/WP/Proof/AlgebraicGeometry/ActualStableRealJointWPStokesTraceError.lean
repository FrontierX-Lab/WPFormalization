import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesGrowth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPotential

/-! The tangential Goldman trace error at a puncture tends to zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes


open scoped Matrix.Norms.Elementwise
open Physical.Holonomy.Goldman

theorem trace_error {F H : ℂ → Mat} {R : ℝ}
    (hs : ∀ v : ℂ, v.re < R → ContDiffAt ℝ ∞ F v ∧ ContDiffAt ℝ ∞ H v)
    (hb : ∀ Z ∈ [F, H], ∃ (C : ℝ) (N : ℕ) (r : ℝ), 0 < C ∧
      ∀ v : ℂ, v.re < r → -π ≤ v.im → v.im ≤ π → ∀ d : ℂ, ‖d‖ ≤ 1 →
        ‖fderiv ℝ Z v d‖ ≤ C * (1 + |v.re|) ^ N * Real.exp v.re)
    (X : Mat) : Tendsto (fun w => trace (F (Complex.log w) - X)
      (fderiv ℝ H (Complex.log w) Complex.I)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨C, N, r, hc, hd⟩ := hb F (by simp)
  obtain ⟨D, M, t, hd', ht⟩ := hb H (by simp)
  obtain ⟨B, hB⟩ := (growth (F := F) (R := min R r) (N := N) hc
    (fun v h => (hs v (lt_min_iff.mp h).1).1)
    (fun v h => hd v (lt_min_iff.mp h).2)).1
  have he := (growth (F := H) (R := min R t) (N := M) hd'
    (fun v h => (hs v (lt_min_iff.mp h).1).2)
    (fun v h => ht v (lt_min_iff.mp h).2)).2
  have hu := he.norm.const_mul (‖Periods.dot‖ * (B + ‖X‖))
  rw [norm_zero, mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [hB] with w hw
  let Y := F (Complex.log w) - X
  have hY : ‖Y‖ ≤ B + ‖X‖ := (norm_sub_le _ _).trans (add_le_add_left hw _)
  have hk := (Periods.dot.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  exact ((Periods.dot Y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
