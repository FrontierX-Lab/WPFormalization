import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrapRule

/-! A uniform lower bound on the critical mass of the obstruction for
an arbitrary sufficiently large starting label. -/

noncomputable section
set_option autoImplicit false
open Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem scan_shift (t : Forest) (x s d : ℤ) :
    scan t (x + d) (s + d) = scan t x s + d := by
  induction t generalizing x s with
  | nil => rfl
  | node i l r ih₁ ih₂ =>
    rw [scan_node, scan_node]
    have he : offspring (x + d) i = offspring x i + d := by unfold offspring; omega
    simp only [next, he, add_left_inj]
    split
    · rw [show s + d - 1 = s - 1 + d by omega, ih₂]
    · rw [ih₁, ih₂]

theorem trap_of_smooth {x : ℤ} (hx : 0 < x) {t : Forest}
    (hs : smoothScan t 0 (-1) (-x) x) (hd : floorLabel t 0 ≤ -2 * x) : Trap x t := by
  have hc : scan t 0 (-1) < -x := by
    by_contra! h
    have := hs.floor (by omega) hx h
    omega
  have he := scan_shift t 0 (-1) x
  rw [zero_add, show -1 + x = x - 1 by omega] at he
  apply trap_of_scan
  omega

theorem trap_mass_at {K : ℕ} (hK : 10 ^ 100 ≤ K) {x : ℤ}
    (hx : (entrance 0 : ℤ) + 2 ≤ x) :
    ∃ F : Finset Forest, (∀ u ∈ F, Trap x u) ∧
      (reward 0 / (16 * (K : ℝ)) ^ 2) / (x : ℝ) ^ 2 ≤ ∑ u ∈ F, treeWeight u := by
  let R := x.toNat
  have he : (R : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hp : 0 < x := by omega
  have hr : 0 < R := by omega
  have hk : x ≤ (K : ℤ) * R := by
    rw [he]
    exact le_mul_of_one_le_left hp.le (by omega)
  have hh : band K R = 16 * ((K : ℤ) * R) := by rw [band, mul_assoc]
  have hz : (R : ℝ) = x := by exact_mod_cast he
  have h₀ : (0 : ℝ) < x := by exact_mod_cast hp
  have hb : 64 * (R : ℝ) ≤ bonus 0 * ((x : ℝ) + 1) ^ 2 := by
    have h₁ : 64 / bonus 0 < (entrance 0 : ℝ) :=
      Classical.choose_spec (exists_nat_gt (64 / bonus 0))
    have h₂ : (entrance 0 : ℝ) ≤ x := by exact_mod_cast (show (entrance 0 : ℤ) ≤ x by omega)
    have h₃ := (div_lt_iff₀ (bonus_pos 0)).mp (h₁.trans_le h₂)
    rw [hz]
    linarith only [mul_lt_mul_of_pos_right h₃ h₀, mul_pos (bonus_pos 0) h₀, bonus_pos 0]
  obtain ⟨F, hf, hm⟩ := reverse_mass hK hr (D := 5000 * band K R) (by omega) le_rfl []
    (by simp) (H := R) (by rw [List.length_nil]; omega) (by rw [List.length_nil]; omega) hp hb
  refine ⟨F, ?_, ?_⟩
  · intro u hu
    obtain ⟨ha, hs, _⟩ := hf u hu
    rw [he] at hs
    exact trap_of_smooth hp hs (by have := ha.hits; omega)
  · rw [List.length_nil, band, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_natCast, hz, mul_pow, div_mul_eq_div_div] at hm
    exact hm

theorem trap_mass : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℤ in atTop,
    ∃ F : Finset Forest, (∀ u ∈ F, Trap x u) ∧ ε / (x : ℝ) ^ 2 ≤ ∑ u ∈ F, treeWeight u := by
  refine ⟨reward 0 / (16 * ((10 ^ 100 : ℕ) : ℝ)) ^ 2,
    div_pos (reward_pos 0) (by positivity), ?_⟩
  exact (eventually_ge_atTop ((entrance 0 : ℤ) + 2)).mono fun _ h => trap_mass_at le_rfl h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
