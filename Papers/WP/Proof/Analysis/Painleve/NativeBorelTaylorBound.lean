import Papers.WP.Proof.Analysis.Painleve.Borel.BorelCubicBound

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set

/-- The genuine Taylor polynomial of the actual Borel disk germ. -/
def borelTaylorPolynomial (M : ℕ) (p : ℂ) : ℂ :=
  ∑ n ∈ Finset.range M, (coefficient n : ℂ) * p^n

lemma H_taylor_tail_hasSum (M : ℕ) {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => (coefficient (n+M) : ℂ) * p^(n+M))
      (H p - borelTaylorPolynomial M p) := by
  exact (hasSum_nat_add_iff' M).mpr (H_hasSum hp)

lemma H_taylor_remainder_bound (M : ℕ) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ‖H p - borelTaylorPolynomial M p‖ ≤ 2 * ‖p‖^M := by
  have hlt : ‖p‖ < 1 := by linarith
  have hg : HasSum (fun n : ℕ => ‖p‖^M * ((1/2 : ℝ)^n)) (2 * ‖p‖^M) := by
    simpa only [mul_comm] using hasSum_geometric_two.mul_left (‖p‖^M)
  apply (H_taylor_tail_hasSum M hlt).norm_le_of_bounded hg
  intro n
  calc
    ‖(coefficient (n+M) : ℂ) * p^(n+M)‖ ≤ ‖p‖^(n+M) := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (coefficient_complex_norm_le_one (n+M))
    _ = ‖p‖^M * ‖p‖^n := by rw [pow_add]; ring
    _ ≤ ‖p‖^M * ((1/2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp n) (by positivity)

lemma slitBorelH_taylor_remainder_bound (M : ℕ) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ‖slitBorelH p - borelTaylorPolynomial M p‖ ≤ 2 * ‖p‖^M := by
  rw [slitBorelH_eq_H (by linarith : ‖p‖ < 1)]
  exact H_taylor_remainder_bound M hp

def rayTaylorConstant (u : ℂ) (M : ℕ) : ℝ :=
  2 + (rayVolterraRadius (2/|u.im|) + M) * 2^M

lemma rayTaylorConstant_pos (u : ℂ) (M : ℕ) : 0 < rayTaylorConstant u M := by
  unfold rayTaylorConstant rayVolterraRadius
  positivity

/-- A fixed Taylor order gives a true global remainder bound on each actual
Laplace ray. No analytic expansion at infinity is assumed. -/
theorem slitBorelH_unitRay_taylor_exp_bound (M : ℕ) {u : ℂ}
    (hunit : ‖u‖ = 1) (him : u.im ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖slitBorelH ((t : ℂ)*u) - borelTaylorPolynomial M ((t : ℂ)*u)‖ ≤
      rayTaylorConstant u M * t^M *
        Real.exp (rayVolterraWeight (2/|u.im|)*t) := by
  have hb : 0 < rayVolterraWeight (2/|u.im|) := by unfold rayVolterraWeight; positivity
  have hr : 0 < rayVolterraRadius (2/|u.im|) := by unfold rayVolterraRadius; positivity
  have hp : ‖(t : ℂ)*u‖ = t := by
    rw [norm_mul, Complex.norm_of_nonneg ht, hunit, mul_one]
  have he : 1 ≤ Real.exp (rayVolterraWeight (2/|u.im|)*t) :=
    Real.one_le_exp (mul_nonneg hb.le ht)
  by_cases hs : t ≤ 1/2
  · have h := slitBorelH_taylor_remainder_bound M (p := (t : ℂ)*u) (by rwa [hp])
    rw [hp] at h
    apply h.trans
    have hc : 2 ≤ rayTaylorConstant u M := by
      unfold rayTaylorConstant
      linarith [mul_nonneg (add_nonneg hr.le (Nat.cast_nonneg M))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M)]
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg ht M)).trans
      (le_mul_of_one_le_right (by positivity) he)
  · have htwo : 1 ≤ 2*t := by linarith
    have hpoly : ‖borelTaylorPolynomial M ((t : ℂ)*u)‖ ≤ (M : ℝ)*(2*t)^M := by
      calc
        _ ≤ ∑ n ∈ Finset.range M, ‖(coefficient n : ℂ)*((t : ℂ)*u)^n‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range M, (2*t)^M := by
          apply Finset.sum_le_sum
          intro n hn
          rw [norm_mul, norm_pow, hp]
          calc
            _ ≤ t^n := mul_le_of_le_one_left (pow_nonneg ht n)
              (coefficient_complex_norm_le_one n)
            _ ≤ (2*t)^n := pow_le_pow_left₀ ht (by linarith) n
            _ ≤ (2*t)^M := pow_le_pow_right₀ htwo (Finset.mem_range.mp hn).le
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpower : 1 ≤ (2*t)^M := one_le_pow₀ htwo
    calc
      _ ≤ ‖slitBorelH ((t : ℂ)*u)‖ + ‖borelTaylorPolynomial M ((t : ℂ)*u)‖ :=
        norm_sub_le _ _
      _ ≤ rayVolterraRadius (2/|u.im|)*Real.exp (rayVolterraWeight (2/|u.im|)*t) +
          (M : ℝ)*(2*t)^M := add_le_add (slitBorelH_unitRay_exp_bound hunit him t ht) hpoly
      _ ≤ (rayVolterraRadius (2/|u.im|) + M)*(2*t)^M*
          Real.exp (rayVolterraWeight (2/|u.im|)*t) := by
        have h1 := mul_le_mul_of_nonneg_left hpower
          (mul_nonneg hr.le (Real.exp_pos (rayVolterraWeight (2/|u.im|)*t)).le)
        have h2 := le_mul_of_one_le_right
          (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by positivity : 0 ≤ 2*t) M)) he
        calc
          _ ≤ (rayVolterraRadius (2/|u.im|)*Real.exp (rayVolterraWeight (2/|u.im|)*t)) *
              (2*t)^M + ((M : ℝ)*(2*t)^M)*Real.exp (rayVolterraWeight (2/|u.im|)*t) :=
            add_le_add (by simpa only [mul_one] using h1) h2
          _ = _ := by ring
      _ ≤ _ := by
        rw [mul_pow]
        unfold rayTaylorConstant
        nlinarith [mul_nonneg (pow_nonneg ht M) (Real.exp_pos (rayVolterraWeight (2/|u.im|)*t)).le]

end WP.Analysis.PainleveBorel
