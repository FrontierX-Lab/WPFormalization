import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The two scalar comparisons for the thick part and short cores in Appendix V. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.OrbitalGaussian
open Real Set MeasureTheory

/-- The factor on a unit length bin is uniform in the period and repetition. -/
theorem orbital_unit_bin (ell u j : ℝ) (heu : ell ≤ u)
    (hj : 1 ≤ j) (hju : j ≤ u) (huj : u ≤ j + 1) :
    ell / (2 * Real.sinh (u / 2)) ≤
      (1 / (1 - Real.exp (-1))) * (j + 1) * Real.exp (-j / 2) := by
  have hpos : 0 < 1 - Real.exp (-1) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  have hex : Real.exp (-u) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (neg_le_neg (hj.trans hju))
  have heq : 2 * Real.sinh (u / 2) = Real.exp (u / 2) * (1 - Real.exp (-u)) := by
    rw [Real.sinh_eq, mul_sub, ← Real.exp_add, show u / 2 + -u = -(u / 2) by ring]
    ring
  calc
    _ = ell * Real.exp (-u / 2) / (1 - Real.exp (-u)) := by
      rw [heq, neg_div, Real.exp_neg (u / 2), div_mul_eq_div_div, ← div_eq_mul_inv]
    _ ≤ (j + 1) * Real.exp (-j / 2) / (1 - Real.exp (-1)) := by
      exact div_le_div₀ (by positivity) (mul_le_mul (heu.trans huj)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith))
        hpos (sub_le_sub_left hex 1)
    _ = _ := by ring

/-- Each retained repetition uses a disjoint interval of exactly one period.
The constant is one for every positive period strictly below the diameter. -/
theorem short_core_integral_comparison (c ell d B : ℝ)
    (hc : 0 < c) (he : 0 < ell) (hd : ell < 2 * d) :
    let f : ℝ → ℝ := fun u => Real.exp (-u / 2 - c * u ^ 2)
    let g : ℕ → ℝ := fun n => if B ≤ ((n : ℝ) + 1) * ell then
      ell * f (((n : ℝ) + 1) * ell) else 0
    IntegrableOn f (Ioi (B - 2 * d)) ∧ Summable g ∧
      (∑' n, g n) ≤ ∫ u in Ioi (B - 2 * d), f u := by
  intro f g
  let a (n : ℕ) := (n : ℝ) * ell
  let b (n : ℕ) := ((n : ℝ) + 1) * ell
  let s (n : ℕ) := if B ≤ b n then Ioc (a n) (b n) else ∅
  have heq (n : ℕ) : b n - a n = ell := by dsimp [a, b]; ring
  have hf : IntegrableOn f (Ioi (B - 2 * d)) := by
    have hg := (integrable_exp_neg_mul_sq hc).const_mul (Real.exp (-(B - 2 * d) / 2))
    refine hg.integrableOn.mono' (by dsimp [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change B - 2 * d < u at hu
    dsimp [f]
    rw [abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hs (n : ℕ) : s n ⊆ Ioc (a n) (b n) := by
    dsimp [s]
    split <;> simp
  have hsub : (⋃ n, s n) ⊆ Ioi (B - 2 * d) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    by_cases h : B ≤ b n
    · have hnx := (hs n hn).1
      exact show B - 2 * d < x by linarith [heq n]
    · simp [s, h] at hn
  have hmeas (n : ℕ) : MeasurableSet (s n) := by
    dsimp [s]
    split
    · exact measurableSet_Ioc
    · exact MeasurableSet.empty
  have hsep {n m : ℕ} (hm : n < m) : Disjoint (s n) (s m) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hl : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hbm : b n ≤ a m := mul_le_mul_of_nonneg_right hl he.le
    exact (not_lt.mpr ((hs n hx).2.trans hbm)) (hs m hy).1
  have hdis : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro n m h
    rcases lt_or_gt_of_ne h with h | h
    · exact hsep h
    · exact (hsep h).symm
  have hsum := hasSum_integral_iUnion hmeas hdis (hf.mono_set hsub)
  have hbound (n : ℕ) : g n ≤ ∫ u in s n, f u := by
    change (if B ≤ b n then ell * f (b n) else 0) ≤ _
    by_cases h : B ≤ b n
    · simp only [s, h, ↓reduceIte]
      have hle : a n ≤ b n := by linarith [heq n]
      calc
        _ = ∫ _ in Ioc (a n) (b n), f (b n) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, heq, smul_eq_mul]
        _ ≤ _ := by
          have hinc : Ioc (a n) (b n) ⊆ Ioi (B - 2 * d) := by
            intro x hx
            exact show B - 2 * d < x by linarith [heq n, hx.1]
          apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (hf.mono_set hinc) measurableSet_Ioc
          intro u hu
          have h0 : 0 ≤ a n := by dsimp [a]; positivity
          have hpow : c * u ^ 2 ≤ c * b n ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (h0.trans hu.1.le) hu.2 2) hc.le
          apply Real.exp_le_exp.mpr
          linarith [hu.2]
    · simp [s, h]
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g, f]; split <;> positivity
  have hgs := hsum.summable.of_nonneg_of_le hg hbound
  refine ⟨hf, hgs, (hgs.tsum_le_tsum hbound hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  exact setIntegral_mono_set hf (ae_of_all _ fun x => (Real.exp_pos _).le)
    (ae_of_all _ fun _ hx => hsub hx)

end WP.V5.Stage1.OrbitalGaussian
