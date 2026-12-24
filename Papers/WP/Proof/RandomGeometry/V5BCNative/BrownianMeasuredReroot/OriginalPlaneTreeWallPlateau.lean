import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallProfile

/-! Inserting any finite prescribed list has a positive cost per entry,
independent of the scale. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem hit_pos {x : ℤ} (hx : 0 ≤ x) : 0 < hitMass x := by
  have h₁ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  rw [hit_formula hx]
  positivity

theorem hit_ge {x y : ℤ} (hx : 0 ≤ x) (hy : x ≤ y) : hitMass y ≤ hitMass x := by
  have h₁ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h₂ : (x : ℝ) ≤ y := by exact_mod_cast hy
  rw [hit_formula (hx.trans hy), hit_formula hx]
  gcongr
  linarith

variable {K R : ℕ} {D : ℤ}

private theorem chain_next (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    {p : ℤ} (hp : legal K R p) (ps : List ℤ) (u : ℝ) (hu : 0 ≤ u)
    (ih : ∀ x : ℤ, 3 * band K R ≤ x → x ≤ 5 * band K R →
      u * profile (band K R) x ≤ chainMass K R D ps x)
    (x : ℤ) (hl : 3 * band K R ≤ x) (hr : x ≤ 5 * band K R) :
    u * (chance * profile (band K R) x) ≤ chainMass K R D (p :: ps) x := by
  let h := band K R
  have hh := band_large hK hR
  refine transfer_compare hh (fun y => u * (chance * profile h y))
    (chainMass K R D (p :: ps)) ?_ ?_ ?_ hl hr
  · rw [profile_left, mul_zero, mul_zero]
    exact amount_nonneg _
  · rw [profile_right, mul_zero, mul_zero]
    exact amount_nonneg _
  intro y hy hy'
  have hs : u * (∑ i, profile h (offspring y i)) ≤
      ∑ i, chainMass K R D ps (offspring y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply ih <;> unfold offspring <;> omega
  have hc := chain_step hK hR hD ⟨hy, hy'⟩ hp ps
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (zero_le_one.trans (keep_bounds hh).1))
    (by unfold rate; positivity : 0 ≤ rate h)
  have he := mul_le_mul_of_nonneg_left (profile_sub hh y) hu
  rw [transfer_mul h (fun x => chance * profile h x) u]
  unfold transfer at he ⊢
  unfold h at *
  linarith only [he, hi, hc]

theorem plateau (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p) (x : ℤ)
    (hl : 3 * band K R ≤ x) (hr : x ≤ 5 * band K R) :
    chance ^ ps.length * hitMass (D + 5 * band K R) * profile (band K R) x ≤
      chainMass K R D ps x := by
  have hh := band_large hK hR
  have hd : 0 ≤ D := le_trans (by positivity) hD
  have hb := (hit_pos (show 0 ≤ D + 5 * band K R by omega)).le
  induction ps generalizing x with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    refine le_trans (mul_le_of_le_one_right hb (profile_le hh hl hr)) ?_
    refine le_trans (hit_ge (x := x - -D) (by omega) (by omega)) ?_
    rw [← amount_hit]
    exact amount_mono fun _ ht => Chain.base ht
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, legal K R q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hi := chain_next hK hR hD (hp p (by simp)) ps _
      (mul_nonneg (pow_nonneg chance_pos.le _) hb) (ih hp') x hl hr
    rw [List.length_cons, pow_succ]
    refine le_trans (le_of_eq ?_) hi
    ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
