import Papers.WP.Proof.Spectral.Huang.Adapters.ProvedRawTail

/-! The elementary genus conditions in Huang's unabsorbed estimate are
eventually valid uniformly throughout the new critical envelope. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped Topology

lemma critical_linear_domain (M θ : ℝ) (_hM : 0 < M) (hθ : θ < 1 / 2) :
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      s ≤ M * sqrt g → t ≤ g ^ θ → 128 * t * s ≤ g := by
  have hd : 0 < (1 / 2 : ℝ) - θ := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (128 * M))] with g hg hlarge
  intro s t hs ht hsb htb
  have hgθ := (rpow_pos_of_pos hg θ).le
  have heq : g ^ ((1 / 2 : ℝ) - θ) * (g ^ θ * sqrt g) = g := by
    rw [sqrt_eq_rpow, ← mul_assoc, ← rpow_add hg, ← rpow_add hg]
    norm_num
  calc
    128 * t * s ≤ 128 * g ^ θ * (M * sqrt g) := by
      gcongr
    _ = (128 * M) * (g ^ θ * sqrt g) := by ring
    _ ≤ g ^ ((1 / 2 : ℝ) - θ) * (g ^ θ * sqrt g) :=
      mul_le_mul_of_nonneg_right hlarge (mul_nonneg hgθ (sqrt_nonneg _))
    _ = g := heq

lemma critical_linear_domain_nat (M θ : ℝ) (hM : 0 < M) (hθ : θ < 1 / 2) :
    ∀ᶠ g : ℕ in atTop, ∀ n t : ℕ,
      (n + 1 : ℝ) ≤ M * sqrt g → (t : ℝ) ≤ (g : ℝ) ^ θ →
      128 * t * (n + 1) ≤ g := by
  have h := (critical_linear_domain M θ hM hθ).filter_mono
    (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  filter_upwards [h] with g hg
  intro n t hn ht
  have hx := hg (n + 1) t (by positivity) (by positivity) hn ht
  change (128 : ℝ) * t * (n + 1 : ℝ) ≤ (g : ℝ) at hx
  exact_mod_cast hx

lemma rawTailDomain_of_linear (g n m R : ℕ) (hg : 3 ≤ g) (hm : 1 ≤ m)
    (hlinear : 128 * (R + m + 1) * (n + 1) ≤ g) :
    RawTailDomain g n m R
      ⌊(ambientFactorialIndex g n : ℝ) / (64 * (n + 1 : ℝ))⌋₊ := by
  let t := R + m + 1
  let N := ambientFactorialIndex g n
  let q : ℝ := (N : ℝ) / (64 * (n + 1 : ℝ))
  let J := ⌊q⌋₊
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hs : 1 ≤ n + 1 := by omega
  have hlinear' : 128 * t * (n + 1) ≤ g := hlinear
  have htg : 128 * t ≤ g := by
    simpa using (Nat.mul_le_mul_left (128 * t) hs).trans hlinear'
  have hng : n ≤ g := by
    have hprod : n + 1 ≤ 128 * t * (n + 1) := by
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNlo : g ≤ N := by dsimp [N, ambientFactorialIndex]; omega
  have hNhi : N ≤ 3 * g := by dsimp [N, ambientFactorialIndex]; omega
  have hD : g + max m (R + 1) ≤ N + 1 := by
    have hd : max m (R + 1) ≤ t := by dsimp [t]; omega
    dsimp [N, ambientFactorialIndex]
    omega
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have h2t : 2 * (t : ℝ) ≤ q := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (n + 1 : ℝ))).mpr
    have hx : (128 * t * (n + 1) : ℝ) ≤ N := by
      exact_mod_cast hlinear.trans hNlo
    nlinarith
  have htJ : t ≤ J := Nat.le_floor (by linarith)
  have hJlo : (N : ℝ) / (128 * (n + 1 : ℝ)) ≤ J := by
    have hq2 : 2 ≤ q := by
      have : (2 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := Nat.lt_floor_add_one q
    change q < (J : ℝ) + 1 at hh
    have heq : (N : ℝ) / (128 * (n + 1 : ℝ)) = q / 2 := by
      dsimp [q]
      field_simp
      ring
    rw [heq]
    linarith
  have hJhi : 2 * J ≤ N := by
    have hf : (J : ℝ) ≤ q := Nat.floor_le hq0
    have hqN : q ≤ (N : ℝ) / 2 := by
      dsimp [q]
      apply div_le_div_of_nonneg_left hN0 (by norm_num : (0 : ℝ) < 2)
      nlinarith
    have : (2 * J : ℝ) ≤ N := by linarith
    exact_mod_cast this
  exact ⟨hlinear, hNlo, hNhi, hD, htJ, hJlo, hJhi, rfl⟩

lemma critical_volume_normalization (κ M : ℝ) (hκ : 0 < κ) (hM : 0 < M)
    {g n : ℕ} (hg : 0 < g) (hn : (n + 1 : ℝ) ≤ M * sqrt g) :
    1 ≤ exp (κ * M ^ 2 / 2) ∧
      (exp (κ * M ^ 2 / 2))⁻¹ ≤
        exp (-κ * (n : ℝ) * (n + 1 : ℝ) / (2 * g)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hs : (n + 1 : ℝ) ^ 2 ≤ M ^ 2 * g := by
    have hm : 0 ≤ M * sqrt g := by positivity
    have hh := sq_le_sq₀ (by positivity : (0 : ℝ) ≤ n + 1) hm |>.mpr hn
    nlinarith [sq_sqrt hg0.le]
  have hb : (n : ℝ) * (n + 1 : ℝ) ≤ M ^ 2 * g := by nlinarith
  constructor
  · exact one_le_exp_iff.mpr (by positivity)
  · rw [← exp_neg]
    apply exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * g)).mpr
    nlinarith

end WP.V5.Spectral
