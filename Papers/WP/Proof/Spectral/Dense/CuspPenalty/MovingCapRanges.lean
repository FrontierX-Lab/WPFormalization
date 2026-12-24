import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

/-! Passing from the subcubic range and each fixed positive cubic threshold
to arbitrary dense sequences of actual genus and cusp counts. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped ENNReal Topology

namespace WP.V5.DenseGeometry

/-- A bound tested on all sequences in the two ranges controls the original
array, even when its cusp counts oscillate between the ranges. -/
theorem dense_probability_of_two_ranges (p : ℕ → ℕ → ℝ≥0∞)
    (hLow : ∀ n : ℕ → ℕ, DenseGrowth n →
      Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0) →
      Tendsto (fun g => p g (n g)) atTop (𝓝 0))
    (hHigh : ∀ n : ℕ → ℕ, DenseGrowth n → ∀ θ : ℝ, 0 < θ →
      (∀ᶠ g in atTop, θ ≤ (n g : ℝ) / (g : ℝ) ^ 3) →
      Tendsto (fun g => p g (n g)) atTop (𝓝 0))
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => p g (n g)) atTop (𝓝 0) := by
  have hCast : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  refine ⟨fun _ hy => Eventually.of_forall fun _ => hy.trans_le zero_le, ?_⟩
  intro y hy
  have hBound (θ : ℝ) (hθ : 0 < θ) :
      ∀ᶠ g in atTop, θ ≤ (n g : ℝ) / (g : ℝ) ^ 3 → p g (n g) < y := by
    let m := fun g : ℕ => if θ ≤ (n g : ℝ) / (g : ℝ) ^ 3 then n g else max (n g) (g^4)
    have hm : DenseGrowth m := by
      apply tendsto_atTop_mono' atTop _ hn
      filter_upwards with g
      have hle : n g ≤ m g := by unfold m; split <;> simp
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
    have hlarge : ∀ᶠ g in atTop, θ ≤ (m g : ℝ) / (g : ℝ) ^ 3 := by
      filter_upwards [hCast.eventually_ge_atTop θ] with g hg
      by_cases h : θ ≤ (n g : ℝ) / (g : ℝ) ^ 3
      · simpa only [m, ite_eq_left h] using h
      have hp : 0 < (g : ℝ) := hθ.trans_le hg
      have hle : g^4 ≤ m g := by simpa only [m, ite_eq_right h] using le_max_right (n g) (g^4)
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ (g : ℝ) * (g : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hg (by positivity)
        _ = (g : ℝ)^4 := by ring
        _ ≤ _ := by exact_mod_cast hle
    filter_upwards [(hHigh m hm θ hθ hlarge).eventually_lt_const hy] with g hg
    intro h
    simpa only [m, ite_eq_left h] using hg
  let u := fun g : ℕ => if p g (n g) < y then g^2 else n g
  have hu : DenseGrowth u := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [hn.eventually_ge_atTop c, hCast.eventually_ge_atTop c,
      hCast.eventually_gt_atTop 0] with g h h' hg
    by_cases hx : p g (n g) < y
    · simpa only [u, ite_eq_left hx, Nat.cast_mul, pow_two, mul_div_cancel_right₀ _ hg.ne'] using h'
    · simpa only [u, ite_eq_right hx] using h
  have hz : Tendsto (fun g => (u g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le (by positivity), ?_⟩
    intro θ hθ
    filter_upwards [hBound θ hθ, hCast.inv_tendsto_atTop.eventually_lt_const hθ,
      hCast.eventually_gt_atTop 0] with g h h' hg
    by_cases hx : p g (n g) < y
    · have he : (u g : ℝ) / (g : ℝ) ^ 3 = (g : ℝ)⁻¹ := by
        simp only [u, ite_eq_left hx, Nat.cast_pow]
        field_simp
      rwa [he]
    · simpa only [u, ite_eq_right hx] using (lt_of_not_ge fun hge => hx (h hge))
  filter_upwards [(hLow u hu hz).eventually_lt_const hy] with g hg
  by_contra hx
  exact hx (by simpa only [u, ite_eq_right hx] using hg)

end WP.V5.DenseGeometry
