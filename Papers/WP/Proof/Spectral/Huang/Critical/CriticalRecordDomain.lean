import Papers.WP.Proof.Spectral.CriticalDeepAbsorption
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped Topology

/-- Every fixed polynomial-in-order, linear-in-cusps classical genus threshold
holds uniformly on the new critical envelope after reducing its exponent. -/
theorem critical_record_genus_domain (M θ : ℝ) (C : ℕ) (_hM : 0 < M)
    (hθ : θ * C < 1 / 2) :
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      s ≤ M * sqrt g → t ≤ g ^ θ → (C * t) ^ C * s ≤ g := by
  have hd : 0 < (1 / 2 : ℝ) - θ * C := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((C : ℝ) ^ C * M))]
    with g hg hlarge
  intro s t hs ht hsb htb
  have heq : g ^ ((1 / 2 : ℝ) - θ * C) * (g ^ (θ * C) * sqrt g) = g := by
    rw [sqrt_eq_rpow, ← mul_assoc, ← rpow_add hg, ← rpow_add hg]
    norm_num
  calc
    _ ≤ ((C : ℝ) * g ^ θ) ^ C * (M * sqrt g) := by gcongr
    _ = ((C : ℝ) ^ C * M) * (g ^ (θ * C) * sqrt g) := by
      rw [mul_pow, rpow_mul_natCast hg.le]
      ring
    _ ≤ g ^ ((1 / 2 : ℝ) - θ * C) * (g ^ (θ * C) * sqrt g) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = g := heq

theorem critical_record_genus_domain_nat (M θ : ℝ) (C : ℕ) (hM : 0 < M)
    (hθ : θ * C < 1 / 2) :
    ∀ᶠ g : ℕ in atTop, ∀ n t : ℕ,
      (n + 1 : ℝ) ≤ M * sqrt g → (t : ℝ) ≤ (g : ℝ) ^ θ →
      ((C * t : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g := by
  have hevent := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (critical_record_genus_domain M θ C hM hθ)
  filter_upwards [hevent] with g hg
  intro n t hn ht
  simpa only [Nat.cast_mul] using hg (n + 1) t (by positivity) (by positivity) hn ht

lemma critical_sublinear_order (θ : ℝ) (hθ : θ < 1) :
    ∀ᶠ g : ℝ in atTop, ∀ t : ℝ, t ≤ g ^ θ → t ≤ g / 4 := by
  have hd : 0 < 1 - θ := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (4 : ℝ))] with g hg hlarge
  intro t ht
  have heq : g ^ (1 - θ) * g ^ θ = g := by rw [← rpow_add hg]; simp
  have hh := mul_le_mul_of_nonneg_right hlarge (rpow_pos_of_pos hg θ).le
  rw [heq] at hh
  linarith

theorem critical_whole_carrier_exclusion (θ : ℝ) (hθ : θ < 1) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, ∀ T : ℝ, T ≤ (g : ℝ) ^ θ →
      T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) := by
  have hevent := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually (critical_sublinear_order θ hθ)
  filter_upwards [hevent, eventually_ge_atTop 3] with g hg h3
  intro n T hT
  have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hgt : T ≤ (g : ℝ) / 4 := hg T hT
  have hh := mul_le_mul_of_nonneg_right Real.two_le_pi
    (show (0 : ℝ) ≤ (g : ℝ) - 1 + (n : ℝ) / 2 by linarith)
  nlinarith

end WP.V5.Spectral
