import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A sequence of excluded intervals in rescaled visual coordinates
rules out a density point. No measurability of the exceptional set and
no uniform choice of the center or the radius are required. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

/-- The discarded interval may converge tangentially to either side of
the basepoint. Its relative size need only be positive at that point. -/
theorem volume_zero_of_rescaled_holes (S : Set ℝ)
    (h : ∀ x ∈ S, ∃ (b r : ℝ) (y : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < y n) ∧
      Tendsto y atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u ∈ closedBall b r, x + y n * u ∉ S) :
    volume S = 0 := by
  let μ : Measure ℝ := volume
  have hd : ∀ᵐ x ∂μ.restrict S, ∀ k : ℕ, ∀ w δ : ℕ → ℝ,
      Tendsto δ atTop (𝓝[>] 0) → (∀ᶠ n in atTop, x ∈ closedBall (w n) (k * δ n)) →
      Tendsto (fun n => μ (S ∩ closedBall (w n) (δ n)) / μ (closedBall (w n) (δ n)))
        atTop (𝓝 1) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S (k : ℝ)]
      with x hx
    exact fun w δ => hx w δ
  by_contra hn
  obtain ⟨x, hx, hxD⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn hd
  obtain ⟨b, r, y, hr, hy, hlim, hgap⟩ := h x hx
  let w (n : ℕ) := x + y n * b
  let δ (n : ℕ) := y n * r
  have ht : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => mul_pos (hy n) hr⟩
    simpa only [zero_mul] using hlim.mul_const r
  obtain ⟨k, hk⟩ := exists_nat_ge (|b| / r)
  have hnear (n : ℕ) : x ∈ closedBall (w n) (k * δ n) := by
    unfold w δ
    rw [mem_closedBall, dist_comm, Real.dist_eq, add_sub_cancel_left,
      abs_mul, abs_of_pos (hy n), mul_left_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hk) (hy n).le
  have ht₁ := hxD k w δ ht (.of_forall hnear)
  have hz : (fun n => μ (S ∩ closedBall (w n) (δ n)) / μ (closedBall (w n) (δ n))) =ᶠ[atTop]
      fun _ => 0 := by
    filter_upwards [hgap] with n hn
    have hempty : S ∩ closedBall (w n) (δ n) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      let u := (z - x) / y n
      have hu : u ∈ closedBall b r := by
        rw [mem_closedBall, Real.dist_eq,
          show u - b = (z - w n) / y n by unfold u w; field_simp [(hy n).ne']; ring,
          abs_div, abs_of_pos (hy n), div_le_iff₀ (hy n), mul_comm r]
        rw [← Real.dist_eq]
        exact mem_closedBall.mp hz.2
      have he : x + y n * u = z := by
        rw [show y n * u = z - x from mul_div_cancel₀ (z - x) (hy n).ne']
        ring
      exact hn u hu (he.symm ▸ hz.1)
    rw [hempty, measure_empty, ENNReal.zero_div]
  exact one_ne_zero (tendsto_nhds_unique (ht₁.congr' hz) tendsto_const_nhds)

end WP.Geometry.HyperbolicGaps
