import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepFactor

/-! The sum over the three possible steps is controlled by the
uniform loss from earlier siblings. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def saving (x g : ℤ) : ℝ :=
  if g < 4096 then 0 else 15 / (2 * ((x : ℝ) + 1) ^ 2)

variable {x g : ℤ}

theorem potential_balance (hx : 10 ^ 15 ≤ x) (hg : 0 ≤ g) :
    (potential (x - 1) (max 0 (g - 1)) + potential x g + potential (x + 1) (g + 1)) * 2 ≤
      (6 + saving x g) * potential x g := by
  have hx' : 0 ≤ x := by omega
  have h := potential_sum hx hg
  unfold saving
  split
  · rename_i ht
    have hs := mul_le_mul_of_nonneg_right (cushion_small hg ht) (slope_nonneg hx')
    linarith only [h, hs, slope_nonneg hx']
  rename_i ht
  have hs := mul_le_mul_of_nonneg_right (cushion_large (not_lt.mp ht)) (slope_nonneg hx')
  have hp := mul_le_mul_of_nonneg_left (steep_le_potential hx' hg)
    (show 0 ≤ 15 / (2 * ((x : ℝ) + 1) ^ 2) by positivity)
  have he : 15 / (2 * ((x : ℝ) + 1) ^ 2) * steep x = 15 / 2 * slope x := by
    unfold slope
    rw [div_mul_eq_div_div]
    ring
  rw [he] at hp
  linarith only [h, hs, hp, slope_nonneg hx']

def openChild (x g : ℤ) (i : Fin 3) (l : Forest) : Prop :=
  4096 ≤ g → ¬DeepTrap (offspring x i) l

def permits (n : ℕ) (x g : ℤ) : ℝ :=
  ∑ i : Fin 3, restrictedTotal (openChild x g i) n

theorem permits_le (n : ℕ) (x g : ℤ) : permits n x g ≤ 6 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    restricted_total_le_two (openChild x g i) n).trans ?_
  norm_num

theorem permits_loss (hx : 10 ^ 15 ≤ x) (n : ℕ) (g : ℤ) :
    permits n x g ≤ 6 - saving x g := by
  unfold saving
  split
  · simpa using permits_le n x g
  rename_i hg
  have h (i : Fin 3) :
      restrictedTotal (openChild x g i) n ≤ 2 - 5 / (2 * ((x : ℝ) + 1) ^ 2) := by
    have hy : 3000000 ≤ offspring x i := by unfold offspring; omega
    obtain ⟨F, hf, hh⟩ := deep_trap_mass_at hy
    have ht := excluded_mass (P := openChild x g i) (F := F)
      (fun t ht hp => hp (not_lt.mp hg) (hf t ht)) n
    have h₀ : (0 : ℝ) < offspring x i := by exact_mod_cast (show 0 < offspring x i by omega)
    have h₁ : (offspring x i : ℝ) ≤ (x : ℝ) + 1 := by
      exact_mod_cast (show offspring x i ≤ x + 1 by unfold offspring; omega)
    have hc : 5 / (2 * ((x : ℝ) + 1) ^ 2) ≤ 5 / (2 * (offspring x i : ℝ) ^ 2) := by gcongr
    linarith only [hc, hh, ht]
  rw [permits, Fin.sum_univ_three]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h 0, h 1, h 2]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
