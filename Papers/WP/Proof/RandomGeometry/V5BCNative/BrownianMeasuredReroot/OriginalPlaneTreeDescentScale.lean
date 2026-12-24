import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentExchange

/-! Compare probabilities by the actual involution, without summing
over the possible new roots or the signs. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree Boltzmann

theorem empirical_preimage (n : ℕ) (S : Set (Input n)) (e : Equiv.Perm (Input n)) :
    empirical n (e ⁻¹' S) = empirical n S := by
  unfold empirical
  rw [← PMF.toOuterMeasure_map_apply, uniform_map_swap]

theorem descent_of_exchange {n : ℕ} {x y : Input n} {A : ℝ} {k j B : ℕ} {T : ℝ}
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hj : k ≤ j) (hs : scale (n + 1) ≤ (2 * A)⁻¹)
    (he : Exchanges (Nat.succ_pos n) x y) (hm : descentMesh n y A k j B T) :
    verticalMesh n x A k j (B + 4) T := by
  let d := graphD n y (readVertex n y 0) none
  obtain ⟨h₀, h₁⟩ := depth_exchange _ _ _ he
  have hh : d ≤ spanLength n x + scale (n + 1) ∧ spanLength n x ≤ d + scale (n + 1) := by
    have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₀) (scale_pos (n + 1)).le
    have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) (scale_pos (n + 1)).le
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hl hu
    exact ⟨hl, hu⟩
  have hi : 2 * (2 * A)⁻¹ = A⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num),
    one_mul]
  have ha := inv_le_one_of_one_le₀ hA
  intro h₃ h₄
  obtain ⟨γ, hr, hb⟩ := hm (show (2 * A)⁻¹ ≤ d by linarith only [hh, h₃, hi, hs])
    (show d ≤ 2 * A by linarith only [hh, h₄, hi, hs, ha, hA])
  exact verticalMesh_of_route hk hj he h₄ hr hb h₃ h₄

def descentProbability (m : ℕ) (A : ℝ) (k j B : ℕ) (T : ℝ) : ℝ :=
  empirical (m - 1) {y | ¬descentMesh (m - 1) y A k j B T}

theorem verticalProbability_le {m : ℕ} {A : ℝ} {k j : ℕ} (B : ℕ) (T : ℝ)
    (hm : 0 < m) (hA : 1 ≤ A) (hk : 1 ≤ k) (hj : k ≤ j) (hs : scale m ≤ (2 * A)⁻¹) :
    verticalProbability m A k j (B + 4) T ≤ descentProbability m A k j B T := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let S := {y : Input n | ¬descentMesh n y A k j B T}
  apply le_trans _ (empirical_preimage n S (exchangeEquiv (Nat.succ_pos n))).le
  apply empirical_mono
  exact fun x hx hy => hx (descent_of_exchange hA hk hj hs (exchanges_exchange _ _) hy)

def descentWindows : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ (B : ℕ → ℕ) (T τ K r : ℝ),
    0 < τ ∧ τ < 2 ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ window N, sizeMass m * descentProbability m A k j (B j) (T * τ ^ j) ≤
        K * r ^ j / (N : ℝ) ^ 2

theorem published_minimum_of_descent_windows (h : descentWindows) :
    PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_vertical_windows
  intro A hA k hk
  obtain ⟨B, T, τ, K, r, hτ, hτ', hr, hr', hh⟩ := h A hA k hk
  refine ⟨fun j => B j + 4, T, τ, K, r, hτ, hτ', hr, hr', ?_⟩
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hp : 0 < (A : ℝ) := zero_lt_one.trans_le ha
  have ht := markScale_tendsto.eventually
    (gt_mem_nhds (show 0 < (2 * (A : ℝ))⁻¹ by positivity))
  obtain ⟨L, hL⟩ := eventually_atTop.mp ht
  filter_upwards [hh, eventually_ge_atTop k] with j hj hkj
  filter_upwards [hj, eventually_ge_atTop L, eventually_gt_atTop 0] with N hN hNL h₀
  refine le_trans (Finset.sum_le_sum ?_) hN
  intro m hm
  have hn : N ≤ m :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (Finset.mem_Ico.mp hm).1
  exact mul_le_mul_of_nonneg_left (verticalProbability_le _ _ (h₀.trans_le hn)
    ha hk hkj (le_of_lt (hL m (hNL.trans hn)))) (by unfold sizeMass; positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
