import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterSpecies

/-! The same positive mass and additive distance error work at
every large scale and at every permitted centre height. -/

noncomputable section
set_option autoImplicit false
open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux

def screens (B s u : ℕ) (U : ℤ) := boundedScreen B s (64 * u) (U * u)

def uniformScreens (K B : ℕ) (U : ℤ) (b : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ K * n →
    reserveRate (screens B s (K * n) U) (K * n : ℕ) b

theorem band_scale (K n : ℕ) :
    band K (64 * n) = 1024 * ((K * n : ℕ) : ℤ) := by
  unfold band
  push_cast
  ring

theorem uniform_screens {K : ℕ} (hK : 10 ^ 100 ≤ K) :
    ∃ (B : ℕ) (U : ℤ) (b : ℝ), 5000000 ≤ U ∧ 0 < b ∧ uniformScreens K B U b := by
  obtain ⟨B, ε, he, hm⟩ := trim_uniform hK
  obtain ⟨J, hj, hj'⟩ := choose_ceiling (allowance_pos he)
  let M := J + 1000000
  have hM : 1 ≤ M := by unfold M; omega
  have hM' : 4 ≤ allowance ε * (M : ℝ) ^ 2 := by
    apply hj'.trans
    have hb := allowance_pos he
    have h₀ : 0 < J := by omega
    have h₁ : (J : ℝ) ≤ M := by exact_mod_cast (show J ≤ M by unfold M; omega)
    gcongr
  refine ⟨B, M + 4000000, allowance ε, by unfold M; omega, allowance_pos he, ?_⟩
  have ht : Tendsto (fun n : ℕ => 64 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 64)) tendsto_id
  filter_upwards [ht.eventually hm, eventually_gt_atTop 0] with n hn hn' s hs x hx
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hy : 0 < ((K * n : ℕ) : ℤ) := by positivity
  have hr : ((K * (64 * n) : ℕ) : ℤ) = 64 * ((K * n : ℕ) : ℤ) := by
    rw [mul_left_comm K 64, Nat.cast_mul]
    norm_num
  have heq := band_scale K n
  have hlt := hx.strip.2
  unfold shelf at hx
  have hu := screen_from_mass (x := x) (s := s) hn (by rw [hr, heq]; omega)
    (by rw [hr, heq]; omega)
  rw [heq, mul_left_comm K 64] at hu
  push_cast at hu
  refine ⟨fun _ ht => boundedScreen_hit ht, ?_⟩
  exact keep_ceiling hy hlt.le he hM hM' (by simpa using hu)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
