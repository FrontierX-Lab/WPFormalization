import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFirst

/-! The branch tested at distance x from the target has an arbitrary
failure event. A probability of success of order 1/x² suffices. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {x : ℤ} {p : ℝ}

def barrier (p : ℝ) (L x : ℤ) : ℝ :=
  hitMass x * spineFactor p x / spineFactor p L

theorem barrier_nonneg {L : ℤ} (hL : 0 ≤ L) (hx : 0 ≤ x) : 0 ≤ barrier p L x :=
  div_nonneg (mul_nonneg (hit_nonneg x) (factor_pos hx).le) (factor_pos hL).le

theorem barrier_boundary {L : ℤ} (hp : 0 ≤ p) (hx : 0 ≤ x) (h : x ≤ L) :
    hitMass x ≤ barrier p L x := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  rw [barrier, le_div_iff₀ (factor_pos (hx.trans h))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hp)) (hit_nonneg x)

theorem damp_moves (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x)
    {b : ℝ} (h₀ : 0 ≤ b) (hb : b ≤ 2 - 12 * p / (x : ℝ) ^ 2) :
    (∑ i : Fin 3, hitMass (offspring x i) * spineFactor p (offspring x i)) * b ≤
      2 * (∑ i : Fin 3, hitMass (offspring x i)) * spineFactor p x := by
  let S := ∑ i : Fin 3, hitMass (offspring x i)
  have hs : hitMass x ≤ S := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => hitMass (offspring x i))
      (fun i _ => hit_nonneg _) (Finset.mem_univ (1 : Fin 3))
    simpa [S, offspring] using h
  have hp₂ : 0 ≤ 12 * p / (x : ℝ) ^ 2 := by positivity
  have h₂ : b ≤ 2 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hb ((hit_nonneg _).trans hs)
  have h₄ := mul_le_mul_of_nonneg_left hs hp₂
  have h₅ := mul_le_mul_of_nonneg_left h₂
    (div_nonneg (mul_nonneg (by positivity) (hit_nonneg x)) (sq_nonneg (x : ℝ)) :
      0 ≤ 6 * p * hitMass x / (x : ℝ) ^ 2)
  refine (mul_le_mul_of_nonneg_right (move_cost hp hp' hx) h₀).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (factor_pos hx.le).le
  change (S + _) * b ≤ 2 * S
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₃, h₄, h₅]

theorem barrier_step {L : ℤ} (hL : 0 ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x)
    {b : ℝ} (h₀ : 0 ≤ b) (hb : b ≤ 2 - 12 * p / (x : ℝ) ^ 2) :
    ((∑ i : Fin 3, barrier p L (offspring x i)) * b +
      (∑ i : Fin 3, base (offspring x i - 1)) * barrier p L x) / 12 ≤ barrier p L x := by
  have h := damp_moves hp hp' hx h₀ hb
  have he := congrArg (fun a => a * spineFactor p x) (hit_harmonic hx)
  unfold barrier
  rw [← Finset.sum_div]
  have : 0 < spineFactor p L := factor_pos hL
  field_simp
  linarith only [h, he]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
