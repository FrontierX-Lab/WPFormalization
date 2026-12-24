import Papers.WP.Proof.HigherOrder.V5ActualDilatonKernel

/-! The true dilaton row consumes the current profile stage at order L.
Its own cusp error is a conclusion, not a supplied estimate. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_cusp_small_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ, 1 ≤ L → ∀ E : ℝ, 0 ≤ E →
      ExponentialProfileRemainderBound P M A σ₁ L E →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ g p : ℕ, 1 ≤ p → Stable g p → 1 ≤ complexity g p →
      exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 / 2 → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y - truncationValue (formalCusp P Y p) L (1 / (complexity g p : ℝ))| ≤
        D * (E + B ^ L) * exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L := by
  obtain ⟨C, B, Mc, hC, hB, hMc, hprof, _hscalar⟩ := selected_actual_coefficients_ge_one P σ₀ hσ₀ (by linarith)
  obtain ⟨Kw, A₀, hρ, hKw, hA₀, hw, hAi⟩ := selected_actual_dilaton_geometric_bounds
  have hρ0 : 0 < mergerKernelRadius := by linarith
  have hexp : Real.exp (σ₁ + A) < mergerKernelRadius := by
    calc
      _ < Real.exp (Real.log mergerKernelRadius) := Real.exp_lt_exp.mpr hgap
      _ = _ := Real.exp_log hρ0
  obtain ⟨Cw, hCw, hmoment⟩ := exponential_geometric_moment hρ0 hexp hKw 0
  let M₀ := max 2 (max (2 * A) (Mc * A))
  let D := A₀ * Cw * (1 + C) * Real.exp 3 * Real.exp 1 * Real.exp (σ₁ + A)
  refine ⟨D, 2 * B, M₀, by dsimp [D]; positivity, by linarith, le_max_left _ _, ?_⟩
  intro M hM L hL E hE hprofile a ha haA g p hp hs hh hsmall Y hY
  have hAM : 2 * A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMcM : Mc * A ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith [((le_max_left _ _).trans hM : (2 : ℝ) ≤ M)]
  have haM : a ≤ M := by linarith
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  let β := σ₁ + a
  let F := (1 + C) * Real.exp 3 * (Z + 1) ^ L / h ^ L * (E + (2 * B) ^ L)
  have hZ : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0.le ha _ _
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by omega)
  have htwo : 2 ≤ h := by
    have hb := (div_lt_iff₀ hh0).mp hsmall
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    change Z < 1 / 2 * h at hb
    linarith
  have hLh : (L : ℝ) / h ≤ 1 := ((div_le_div_of_nonneg_right hZ hh0.le).trans hsmall.le).trans (by norm_num)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcomp : complexity g (p + 1) = complexity g p + 1 := by unfold complexity Stable at *; omega
  have hcompR : (complexity g (p + 1) : ℝ) = h + 1 := by rw [hcomp]; simp only [Nat.cast_add, Nat.cast_one, h]
  have hpoint (l : ℕ) : |profile P g ((l + 1) :: List.replicate p 0) Y -
      truncationValue (complexityShift (-1) (formalProfile P Y ((l + 1) :: List.replicate p 0))) L (1 / h)| ≤
        F * Real.exp (β * (l + 1 : ℕ)) := by
    let d := (l + 1) :: List.replicate p 0
    have hd : d.length = p + 1 := by simp [d]
    have hsum : d.sum = l + 1 := by simp [d]
    let ED := Real.exp (β * d.sum)
    have hED : 0 ≤ ED := (Real.exp_pos _).le
    have hf (i : ℕ) (hi : i < L) : |PowerSeries.coeff i (formalProfile P Y d)| ≤ C * B ^ i * (Z + 1) ^ i * ED := by
      have hb := hprof i d (by rw [hd]; omega) Y hY
      have hscale : (d.length : ℝ) + Mc * i ≤ Z + 1 := by
        rw [hd, Nat.cast_add, Nat.cast_one]
        have heq : exponentialOrderScale M a (p + 1) L = Z + 1 := by dsimp [Z, exponentialOrderScale]; push_cast; ring
        have hm' := known_loss_shifted_scale_le M Mc A a (p + 1) (p + 1) 0 i L hMc.le ha haA haM hMcM (by omega) (by omega)
        rw [heq] at hm'
        simpa only [Nat.cast_add, Nat.cast_one] using hm'
      have he : Real.exp (σ₀ * d.sum) ≤ ED := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [β]; linarith : σ₀ ≤ β) (Nat.cast_nonneg _))
      simpa only [formalProfile, PowerSeries.coeff_mk] using hb.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale i) (by positivity)) he (Real.exp_pos _).le (by positivity))
    have hx := hprofile a ha haA g d (by rw [hd]; omega) (by rw [hd]; unfold Stable at *; omega)
      (by rw [hd]; unfold Stable complexity at *; omega) Y hY
    have heq : exponentialOrderScale M a d.length L = Z + 1 := by rw [hd]; dsimp [Z, exponentialOrderScale]; push_cast; ring
    rw [hd, hcompR] at hx
    rw [hd] at heq
    rw [heq] at hx
    have hb := shifted_profile_geometric_remainder (profile P g d Y) E ED C B (formalProfile P Y d) L L le_rfl
      (-1) 1 (Z + 1) h (by norm_num) (by norm_num) (by linarith) hh0 (by simpa only [mul_one] using htwo) hLh hE hED hC hB hf
      (by simpa only [sub_neg_eq_add] using hx.trans_eq (by dsimp [ED]; ring))
    simpa only [F, ED, hsum, mul_one] using hb
  have hm := hmoment (fun l => (bCoeff Y (l + 1) : ℂ)) (by
    intro l
    have hpw : mergerKernelRadius ^ l ≤ mergerKernelRadius ^ (l + 1) := by
      simpa only [pow_succ] using le_mul_of_one_le_right (pow_nonneg hρ0.le l) hρ.le
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hw Y hY (l + 1)).trans
      (div_le_div_of_nonneg_left hKw.le (pow_pos hρ0 l) hpw)) β (by dsimp [β]; linarith)
  have hwm : Summable (fun l : ℕ => |bCoeff Y (l + 1)| * Real.exp (β * l)) := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hm.1
  have hws : (∑' l : ℕ, |bCoeff Y (l + 1)| * Real.exp (β * l)) ≤ Cw := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hm.2
  have hpoint' (l : ℕ) : |bCoeff Y (l + 1)| * |profile P g ((l + 1) :: List.replicate p 0) Y -
      truncationValue (complexityShift (-1) (formalProfile P Y ((l + 1) :: List.replicate p 0))) L (1 / h)| ≤
      F * Real.exp β * (|bCoeff Y (l + 1)| * Real.exp (β * l)) := by
    apply (mul_le_mul_of_nonneg_left (hpoint l) (abs_nonneg _)).trans_eq
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
    ring
  have hsumm := Summable.of_nonneg_of_le (fun l => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpoint' (hwm.mul_left (F * Real.exp β))
  have hb := actual_cusp_remainder_bound P g p L hs Y (1 / h) hY
  have hsum := hsumm.tsum_le_tsum hpoint' (hwm.mul_left (F * Real.exp β))
  rw [tsum_mul_left] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hws (by positivity : 0 ≤ F * Real.exp β))
  have htotal := hb.trans (mul_le_mul (hAi Y hY) hsum' (tsum_nonneg fun l => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA₀.le)
  have hpow := parent_add_one_pow_bound (p := p) hM0 ha hL (show L ≤ L from le_rfl)
  have hpow' : (Z + 1) ^ L ≤ Z ^ L * Real.exp 1 := hpow.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((div_le_one hM0).mpr haM)) (pow_nonneg hZ0 L))
  have hbeta : Real.exp β ≤ Real.exp (σ₁ + A) := Real.exp_le_exp.mpr (by dsimp [β]; linarith)
  apply htotal.trans
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul hpow' hbeta (Real.exp_pos _).le (by positivity))
    (show 0 ≤ A₀ * Cw * (1 + C) * Real.exp 3 / h ^ L * (E + (2 * B) ^ L) by positivity)
  convert ht using 1 <;> dsimp [D, F] <;> ring

#print axioms actual_cusp_small_exponential_row
end WP.HigherOrder.V5
