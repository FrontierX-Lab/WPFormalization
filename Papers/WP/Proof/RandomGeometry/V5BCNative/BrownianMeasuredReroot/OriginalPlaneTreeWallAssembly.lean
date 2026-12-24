import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallRise

/-! The full entrance and ordered side-tree event has critical mass of
order at least the inverse square of the label scale. -/

noncomputable section
set_option autoImplicit false
open Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {K R : ℕ} {D : ℤ}

theorem ascent_bound (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p) :
    chance ^ ps.length * hitMass (D + 5 * band K R) / Real.exp 5120 ≤
      ascentMass K R D ps 0 := by
  let h := band K R
  let b := -((K : ℤ) * R / 2)
  let a := chance ^ ps.length * hitMass (D + 5 * h) / Real.exp 5120
  have hh : 1024 ≤ h := band_large hK hR
  have hb : -h ≤ b ∧ h ≤ -64 * b ∧ b ≤ 0 := by
    unfold h band at hh
    unfold h band b
    rw [mul_assoc] at hh ⊢
    omega
  have hd : 0 ≤ D := le_trans (by positivity) hD
  have h₁ := hit_pos (show 0 ≤ D + 5 * h by omega)
  have h₂ := chance_pos
  have ha : 0 ≤ a := by unfold a; positivity
  refine le_trans (le_mul_of_one_le_right ha (rise_root hh hb.2.1)) ?_
  refine transfer_compare hh (fun x => a * rise h b x) (ascentMass K R D ps)
    ?_ ?_ ?_ hb.2.2 (show 0 ≤ 4 * h by omega)
  · rw [rise_left, mul_zero]
    exact amount_nonneg _
  · refine le_trans (mul_le_mul_of_nonneg_left (rise_right hh hb.1) ha) ?_
    have he := plateau hK hR hD ps hp (4 * h) (by change 3 * h ≤ _; omega)
      (by change _ ≤ 5 * h; omega)
    rw [profile_mid hh, mul_one] at he
    unfold a
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact he.trans (amount_mono fun _ ht => Ascent.base ht)
  · intro x hx hx'
    rw [transfer_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (rise_sub hh hx.le) ha)
      (ascent_step hK hR hD ⟨hx, hx'⟩ ps)

def bonus (n : ℕ) : ℝ := chance ^ n / (5007^2 * Real.exp 5120)

theorem bonus_pos (n : ℕ) : 0 < bonus n := by
  have := chance_pos
  unfold bonus
  positivity

private theorem bonus_hit {h : ℤ} (hh : 1024 ≤ h) (hd : 0 ≤ D)
    (hA : D ≤ 5000 * h) (n : ℕ) :
    bonus n / (h : ℝ)^2 < chance ^ n * hitMass (D + 5 * h) / Real.exp 5120 := by
  have h₀ : (1024 : ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : (0 : ℝ) < h := by linarith
  have h₂ : (0 : ℝ) ≤ D := by exact_mod_cast hd
  have h₃ : (D : ℝ) ≤ 5000 * h := by exact_mod_cast hA
  have h₄ := chance_pos
  rw [bonus, hit_formula (by omega)]
  push_cast
  field_simp
  have ha := mul_nonneg
    (show 0 ≤ 5007 * (h : ℝ) - (D + 5 * (h : ℝ) + 1) by linarith)
    (show 0 ≤ (D : ℝ) + 5 * h + 2 by linarith)
  have hb := mul_nonneg
    (show 0 ≤ 5007 * (h : ℝ) - (D + 5 * (h : ℝ) + 2) by linarith)
    (show 0 ≤ 5007 * (h : ℝ) by linarith)
  linarith only [ha, hb, pow_pos h₁ 2]

theorem assembly_mass (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p) :
    ∃ F : Finset Forest, (∀ t ∈ F, Ascent K R D ps 0 t) ∧
      bonus ps.length / (band K R : ℝ)^2 ≤ ∑ t ∈ F, treeWeight t := by
  have hc := (bonus_hit (band_large hK hR) (le_trans (by positivity) hD) hA
    ps.length).trans_le (ascent_bound hK hR hD ps hp)
  obtain ⟨n, hn⟩ := ((selects_sum (Ascent K R D ps 0)).eventually (Ioi_mem_nhds hc)).exists
  exact ⟨selects _ n, fun _ ht => selects_spec ht, le_of_lt hn⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
