import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterRate

/-! Simultaneous first-side and last-side estimates on actual ordered
trees. Each barrier can occur at its own scale. -/

noncomputable section
set_option autoImplicit false
open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def stepHeight (K n i : ℕ) := K * (n * 32 ^ i)

def levels (K n i : ℕ) : ℤ := stepHeight K n i

def stages (K n B s : ℕ) (U : ℤ) (right : Bool) (i : ℕ) : Forest → Prop :=
  success right (levels K n i) (screens B s (stepHeight K n i) U)

def absent (K n B s : ℕ) (U : ℤ) (k : ℕ) (x : ℤ) (t : Forest) : Prop :=
  misses false (levels K n) (stages K n B s U false) k x t ∨
    misses true (levels K n) (stages K n B s U true) k x t

theorem level_next (K n i : ℕ) : levels K n (i + 1) = 32 * levels K n i := by
  unfold levels stepHeight
  rw [pow_succ]
  push_cast
  ring

theorem stepHeight_mono (K n : ℕ) : Monotone (stepHeight K n) := by
  intro i j hij
  unfold stepHeight
  gcongr

theorem stepHeight_ge (K n i : ℕ) : K * n ≤ stepHeight K n i := by
  simpa only [stepHeight, pow_zero, mul_one] using stepHeight_mono K n (Nat.zero_le i)

theorem absent_mass {K B : ℕ} {U : ℤ} {b : ℝ} (hK : 0 < K)
    (hb : 0 < b) (hu : uniformScreens K B U b) :
    ∀ᶠ n : ℕ in atTop, ∀ (s k : ℕ) (x : ℤ), s ≤ K * n → levels K n k ≤ x →
      amount (absent K n B s U k x) ≤ 2 * (1 - fraction b / 2) ^ k * hitMass x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1024] with n hn hn' s k x hs hx
  have hy (i : ℕ) : 1024 ≤ levels K n i := by
    have he := hn'.trans ((Nat.le_mul_of_pos_left n hK).trans (stepHeight_ge K n i))
    unfold levels
    exact_mod_cast he
  have hw (right : Bool) := uniform_decay right hy (level_next K n) hx hb
    (W := fun i => screens B s (stepHeight K n i) U) fun i _ =>
      hN (n * 32 ^ i) (hn.trans (Nat.le_mul_of_pos_right n (by positivity))) s
        (hs.trans (stepHeight_ge K n i))
  rw [mul_assoc, two_mul]
  exact (amount_union (fun _ ht => ht)).trans (add_le_add (hw false) (hw true))

theorem shelter_constants {K : ℕ} (hK : 10 ^ 100 ≤ K) :
    ∃ (B : ℕ) (U : ℤ) (c : ℝ), 5000000 ≤ U ∧ 0 < c ∧ c < 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ (s k : ℕ) (x : ℤ), s ≤ K * n → levels K n k ≤ x →
      amount (absent K n B s U k x) ≤ 2 * c ^ k * hitMass x := by
  obtain ⟨B, U, b, hU, hb, hu⟩ := uniform_screens hK
  have hf := fraction_pos hb
  have he : fraction b ≤ 1 := min_le_right _ _
  exact ⟨B, U, 1 - fraction b / 2, hU, by linarith, by linarith,
    absent_mass (lt_of_lt_of_le (by norm_num) hK) hb hu⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
