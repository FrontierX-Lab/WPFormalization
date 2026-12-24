import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelProjection

/-! Uniform characteristic error for the independent three-valued marks.
The Gaussian factor absorbs the quadratic error, uniformly in the total
number of active ancestral edges. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

def atom (x : ℝ) : ℝ := (1 + 2 * Real.cos x) / 3

private theorem atom_bound (x : ℝ) : |atom x| ≤ 1 := by
  unfold atom
  exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x], by linarith [Real.cos_le_one x]⟩

private theorem atom_error {x b : ℝ} (h : |x| ≤ b) (hb : b ≤ 1) :
    |atom x - Real.exp (-(x ^ 2 / 3))| ≤ b ^ 2 * (1 - Real.exp (-(x ^ 2 / 3))) := by
  have hx : x ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hx' : x ^ 2 ≤ 1 := hx.trans (pow_le_one₀ ((abs_nonneg _).trans h) hb)
  have hc := Real.cos_bound (h.trans hb)
  rw [Even.pow_abs (by decide : Even 4)] at hc
  have he := Real.norm_exp_sub_one_sub_id_le
    (x := -(x ^ 2 / 3)) (by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
                            linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 3)] at he
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  have h₁ : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  calc
    _ ≤ x ^ 4 / 6 := by
      unfold atom
      apply abs_le.mpr
      constructor <;> linarith [show 0 ≤ x ^ 4 by positivity]
    _ ≤ b ^ 2 * (x ^ 2 / 6) := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [he₂, h₁, sq_nonneg x]) (sq_nonneg _)

private theorem prod_error {m : ℕ} (a : Fin m → ℝ) {b : ℝ}
    (h : ∀ i, |a i| ≤ b) (hb : b ≤ 1) (s : Finset (Fin m)) :
    |(∏ i ∈ s, atom (a i)) - Real.exp (-(∑ i ∈ s, a i ^ 2 / 3))| ≤
      b ^ 2 * (1 - Real.exp (-(∑ i ∈ s, a i ^ 2 / 3))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add, Real.exp_add]
    let p := ∏ j ∈ s, atom (a j)
    let g := Real.exp (-(∑ j ∈ s, a j ^ 2 / 3))
    let r := Real.exp (-(a i ^ 2 / 3))
    have hg : 0 < g := Real.exp_pos _
    change |atom (a i) * p - r * g| ≤ b ^ 2 * (1 - r * g)
    rw [show atom (a i) * p - r * g = atom (a i) * (p - g) + (atom (a i) - r) * g by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hg]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (atom_bound _)).trans ih)
      (mul_le_mul_of_nonneg_right (atom_error (h i) hb) hg.le)).trans ?_
    change b ^ 2 * (1 - g) + b ^ 2 * (1 - r) * g ≤ _
    exact le_of_eq (by ring)

private theorem atom_sum (a : ℝ) :
    (∑ i : Fin 3, Complex.exp (((a * ((i.val : ℝ) - 1) : ℝ) : ℂ) * Complex.I)) =
      3 * (atom a : ℂ) := by
  rw [Fin.sum_univ_three]
  norm_num [atom, Complex.ofReal_cos, Complex.cos]
  ring

def markChar {m : ℕ} (a : Fin m → ℝ) : ℂ :=
  (∑ f : Fin m → Fin 3, Complex.exp
    (((∑ i, a i * ((f i).val - 1 : ℝ) : ℝ) : ℂ) * Complex.I)) /
      Fintype.card (Fin m → Fin 3)

theorem markChar_prod {m : ℕ} (a : Fin m → ℝ) :
    markChar a = ((∏ i, atom (a i) : ℝ) : ℂ) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => Fin 3)
    (fun i j => Complex.exp (((a i * ((j.val : ℝ) - 1) : ℝ) : ℂ) * Complex.I))
  unfold markChar
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [← h]
  simp_rw [atom_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Complex.ofReal_prod, mul_div_cancel_left₀ _ (by norm_num)]

/-- Uniform, dimension-free error in the conditional characteristic approximation. -/
theorem markChar_error {m : ℕ} (a : Fin m → ℝ) {b : ℝ}
    (h : ∀ i, |a i| ≤ b) (hb : b ≤ 1) :
    ‖markChar a - (Real.exp (-((∑ i, a i ^ 2) / 3)) : ℂ)‖ ≤ b ^ 2 := by
  rw [markChar_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Finset.sum_div]
  exact (prod_error a h hb _).trans
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (Real.exp_pos _).le))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
