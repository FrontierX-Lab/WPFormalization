import Papers.WP.Proof.HigherOrder.V5LinearCuspLowerBound

/-! Actual one-marking descent is cross-multiplied against its actual
positive cusp. All current and previous error roles remain stage-correct. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma single_weight_scalar_remainder_summand (a R C B E S h : ℝ) (L i : ℕ)
    (hi : i < L) (hC : 0 ≤ C) (hB : 0 ≤ B) (_hE : 0 ≤ E) (hS : 0 ≤ S) (hh : 0 < h)
    (ha : |a| ≤ C * B ^ i * S ^ i) (hR : |R| ≤ E * S ^ (L - i) / h ^ (L - i)) :
    |a| * |1 / h| ^ i * |R| ≤ S ^ L / h ^ L * (C * B ^ i * E) := by
  have hc : |a| * |1 / h| ^ i ≤ C * B ^ i * S ^ i / h ^ i := by
    rw [abs_of_pos (one_div_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by rw [div_pow]; ring)
  apply (mul_le_mul hc hR (abs_nonneg _) (by positivity)).trans_eq
  have hSp : S ^ i * S ^ (L - i) = S ^ L := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  have hhp : h ^ i * h ^ (L - i) = h ^ L := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  calc
    _ = (C * B ^ i * E) * (S ^ i * S ^ (L - i)) / (h ^ i * h ^ (L - i)) := by ring
    _ = _ := by rw [hSp, hhp]; ring

lemma actual_one_genus_small_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ δ₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ, 2 ≤ L → ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4, ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ Ccur H : ℝ, 0 ≤ Ccur → 0 ≤ H → ExponentialRemainderStage P M A σ₁ 1 L Ccur →
      ExponentialRemainderStage P M A σ₁ 2 L H →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ g : ℕ, Stable g 1 → 1 ≤ complexity g 1 →
      exponentialOrderScale M a 1 L / (complexity g 1 : ℝ) < δ₀ → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |genusCorrection P g 1 Y - truncationValue (formalGenus P Y 1) L (1 / (complexity g 1 : ℝ))| ≤
        D * (H + Ccur + (∑ i ∈ Finset.range L, if 1 ≤ i then B ^ i * E (L - i) else 0) + B ^ L) *
          exponentialOrderScale M a 1 L ^ L / (complexity g 1 : ℝ) ^ L := by
  obtain ⟨C, B, Mc, hC, hB, hMc, _hprof, hscalar⟩ := selected_actual_coefficients_ge_one P σ₀ hσ₀ (by linarith)
  obtain ⟨X, hX, hactual⟩ := cuspCorrection_abs_uniform
  obtain ⟨δ, hδ, hδ2, hlower⟩ := actual_one_cusp_linear_lower_bound P
  let K := (1 + C) * Real.exp 3 * X
  let D := 2 * Real.exp 2 * (K + 4 * C + 1)
  let M₀ := max 2 (max (2 * A) (Mc * A))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨D, 2 * B, M₀, δ, by dsimp [D]; positivity, by linarith, le_max_left _ _, hδ, hδ2, ?_⟩
  intro M hM L hL E hE hprev Ccur H hCcur hH hcurrent hhigh a ha haA g hs hh hsmall Y hY
  have hAM : 2 * A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMcM : Mc * A ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith [((le_max_left _ _).trans hM : (2 : ℝ) ≤ M)]
  have haM : a ≤ M := by linarith
  let Z := exponentialOrderScale M a 1 L
  let S := Z + 2
  let h : ℝ := complexity g 1
  let E' : ℕ → ℝ := fun q => if q = L then Ccur else E q
  let V := ∑ i ∈ Finset.range L, (2 * B) ^ i * E' (L - i)
  have hE' : ∀ q, 0 ≤ E' q := by intro q; dsimp [E']; split_ifs; exact hCcur; exact hE q
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g 1 by omega)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0.le ha _ _
  have hZL : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hSL : (L : ℝ) ≤ S := by dsimp [S]; linarith
  have hsmall2 : Z / h < 1 / 2 := hsmall.trans_le hδ2
  have hg := linear_weight_parent_genus_large g 1 L M A a hAM ha haA hh hsmall2
  have htwo : 2 ≤ h := by dsimp [h]; exact_mod_cast (show 2 ≤ complexity g 1 by unfold complexity; omega)
  have hLh : (L : ℝ) / h ≤ 1 := ((div_le_div_of_nonneg_right hZL hh0.le).trans hsmall2.le).trans (by norm_num)
  have hhalf := hlower M A a hAM ha haA g L (by omega) hs hh hsmall Y hY
  have hcomp2 : (complexity g 2 : ℝ) = h + 1 := by
    have he : complexity g 2 = complexity g 1 + 1 := by unfold complexity; omega
    rw [he, Nat.cast_add, Nat.cast_one]
  have hcomp3 : complexity (g - 1) 3 = complexity g 1 := by unfold complexity; omega
  have hscale (p i : ℕ) (hp3 : p ≤ 3) (hi : i ≤ L) : (p : ℝ) + Mc * i ≤ S := by
    have hMa : Mc * a ≤ M := (mul_le_mul_of_nonneg_left haA hMc.le).trans hMcM
    have h1 : Mc * i ≤ M * i / a := (le_div_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_right hMa (Nat.cast_nonneg (α := ℝ) i)])
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ L by exact_mod_cast hi) hM0.le) ha.le
    have hpR : (p : ℝ) ≤ 3 := by exact_mod_cast hp3
    dsimp [S, Z, exponentialOrderScale]
    norm_num only
    linarith
  have hgen (p i : ℕ) (hp : 1 ≤ p) (hp3 : p ≤ 3) (hi : i ≤ L) :
      |PowerSeries.coeff i (formalGenus P Y p)| ≤ C * B ^ i * S ^ i := by
    have hb := (le_add_of_nonneg_left (abs_nonneg _)).trans (hscalar i p hp Y hY)
    simpa only [formalGenus, PowerSeries.coeff_mk] using hb.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hscale p i hp3 hi) i) (by positivity))
  have hshiftcoef (i : ℕ) (hi : i < L) :
      |PowerSeries.coeff i (complexityShift (-1) (formalGenus P Y 2))| ≤ 2 * C * (2 * B) ^ i * S ^ i :=
    real_unit_shift_geometric_coeff _ C B S (-1) (by linarith) hB (by norm_num) L i hi.le hSL
      (fun k hk => hgen 2 k (by omega) (by omega) (hk.trans hi.le))
  have hgen1 (i : ℕ) (hi : i < L) : |PowerSeries.coeff i (formalGenus P Y 1)| ≤ 2 * C * (2 * B) ^ i * S ^ i :=
    (hgen 1 i (by omega) (by omega) hi.le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith : C ≤ 2 * C) (pow_le_pow_left₀ (by linarith) (by linarith : B ≤ 2 * B) i) (by positivity) (by positivity)) (pow_nonneg hS0 i))
  change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M A L H at hhigh
  have hhnext := hhigh a ha haA g 2 (by omega) (by omega) (by unfold Stable; omega) (by unfold complexity; omega) Y hY
  rw [hcomp2] at hhnext
  have hnextscale : exponentialOrderScale M a 2 L ≤ S := by dsimp [S, Z, exponentialOrderScale]; norm_num only; linarith
  have hhnext' : |genusCorrection P g 2 Y - truncationValue (formalGenus P Y 2) L (1 / (h - (-1)))| ≤ H * 1 * S ^ L / (h - (-1)) ^ L := by
    simpa only [sub_neg_eq_add, mul_one] using hhnext.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM0.le ha _ _) hnextscale L) hH)
        (show 0 ≤ (h + 1) ^ L by positivity))
  have hshift := shifted_profile_geometric_remainder (genusCorrection P g 2 Y) H 1 C B (formalGenus P Y 2) L L le_rfl
    (-1) 1 S h (by norm_num) (by norm_num) hSL hh0 (by simpa only [mul_one] using htwo) hLh hH (by norm_num) hC hB
    (by intro i hi; simpa only [mul_one] using hgen 2 i (by omega) (by omega) hi.le) hhnext'
  simp only [mul_one] at hshift
  change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A L Ccur at hcurrent
  have hcusps (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) :
      |cuspCorrection P g 1 Y - truncationValue (formalCusp P Y 1) q (1 / h)| ≤ E' q * S ^ q / h ^ q ∧
      |cuspCorrection P (g - 1) 3 Y - truncationValue (formalCusp P Y 3) q (1 / h)| ≤ E' q * S ^ q / h ^ q := by
    have hcur : ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A q (E' q) := by
      by_cases he : q = L
      · subst q
        simpa only [E', ite_true] using hcurrent
      · have ht := hprev q hq (by omega) 1
        change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A q (E q) at ht
        simpa only [E', ite_eq_right he] using ht
    have hb1 := hcur a ha haA g 1 trivial (by omega) hs hh Y hY
    have hb3 := hcur a ha haA (g - 1) 3 trivial (by omega) (by unfold Stable; omega) (by unfold complexity; omega) Y hY
    rw [hcomp3] at hb3
    have hw (p : ℕ) (hp : p ≤ 3) : exponentialOrderScale M a p q ≤ S := by
      have hpr : (p : ℝ) ≤ 3 := by exact_mod_cast hp
      have hqm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show (q : ℝ) ≤ L by exact_mod_cast hqL) hM0.le) ha.le
      dsimp [S, Z, exponentialOrderScale]
      norm_num only
      linarith
    exact ⟨hb1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM0.le ha _ _) (hw 1 (by omega)) q) (hE' q)) (by positivity)),
      hb3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM0.le ha _ _) (hw 3 (by omega)) q) (hE' q)) (by positivity))⟩
  have hsum1 : (∑ i ∈ Finset.range L, |PowerSeries.coeff i (complexityShift (-1) (formalGenus P Y 2))| * |1 / h| ^ i *
      |cuspCorrection P (g - 1) 3 Y - truncationValue (formalCusp P Y 3) (L - i) (1 / h)|) ≤ S ^ L / h ^ L * (2 * C * V) := by
    have ht := Finset.sum_le_sum (fun i hi => single_weight_scalar_remainder_summand _ _ (2 * C) (2 * B) (E' (L - i)) S h L i
      (Finset.mem_range.mp hi) (by positivity) (by positivity) (hE' _) hS0 hh0 (hshiftcoef i (Finset.mem_range.mp hi))
      (hcusps (L - i) (by have ht := Finset.mem_range.mp hi; omega) (by omega)).2)
    apply ht.trans_eq
    dsimp [V]
    simp only [Finset.mul_sum, mul_assoc]
  have hsum2 : (∑ i ∈ Finset.range L, |PowerSeries.coeff i (formalGenus P Y 1)| * |1 / h| ^ i *
      |cuspCorrection P g 1 Y - truncationValue (formalCusp P Y 1) (L - i) (1 / h)|) ≤ S ^ L / h ^ L * (2 * C * V) := by
    have ht := Finset.sum_le_sum (fun i hi => single_weight_scalar_remainder_summand _ _ (2 * C) (2 * B) (E' (L - i)) S h L i
      (Finset.mem_range.mp hi) (by positivity) (by positivity) (hE' _) hS0 hh0 (hgen1 i (Finset.mem_range.mp hi))
      (hcusps (L - i) (by have ht := Finset.mem_range.mp hi; omega) (by omega)).1)
    apply ht.trans_eq
    dsimp [V]
    simp only [Finset.mul_sum, mul_assoc]
  have hactual3 := hactual P (g - 1) 3 (by omega) (by unfold Stable; omega) Y hY
  have hcross := actual_genus_one_cross_remainder_bound P g (by omega) Y hY hhalf L (1 / h)
  have hcore := hcross.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul hshift hactual3 (abs_nonneg _) (by positivity)) hsum1) hsum2) (by norm_num : (0 : ℝ) ≤ 2))
  have hsplit : V = Ccur + ∑ i ∈ Finset.range L, if 1 ≤ i then (2 * B) ^ i * E (L - i) else 0 := by
    have hp (i : ℕ) (hi : i ∈ Finset.range L) : (2 * B) ^ i * E' (L - i) =
        (if i = 0 then Ccur else 0) + (if 1 ≤ i then (2 * B) ^ i * E (L - i) else 0) := by
      by_cases he : i = 0
      · subst i; simp [E']
      · have hne : L - i ≠ L := by have ht := Finset.mem_range.mp hi; omega
        simp only [E', ite_eq_right hne, ite_eq_right he, ite_eq_left (by omega : 1 ≤ i), zero_add]
    dsimp [V]
    rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_range, show 0 < L by omega, ite_true]
  let V0 := ∑ i ∈ Finset.range L, if 1 ≤ i then (2 * B) ^ i * E (L - i) else 0
  have hV0 : 0 ≤ V0 := Finset.sum_nonneg (fun i hi => by split_ifs; exact mul_nonneg (by positivity) (hE _); exact le_rfl)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE' _))
  have hpow := parent_add_two_pow_bound (p := 1) hM0 ha (by omega : 1 ≤ L) le_rfl
  have hpow' : S ^ L ≤ Z ^ L * Real.exp 2 := hpow.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      have ht := (div_le_one hM0).mpr haM
      calc
        2 * a / M = 2 * (a / M) := by ring
        _ ≤ 2 := by linarith : 2 * a / M ≤ 2)) (pow_nonneg hZ0 L))
  have hnum : 2 * (K * (H + (2 * B) ^ L) + 4 * C * V) ≤
      (2 * (K + 4 * C + 1)) * (H + Ccur + V0 + (2 * B) ^ L) := by
    rw [hsplit]
    have h0 : 0 ≤ H + Ccur + V0 + (2 * B) ^ L := by positivity
    nlinarith [mul_nonneg hK hCcur, mul_nonneg hK hV0, mul_nonneg (by positivity : 0 ≤ 4 * C) hH,
      mul_nonneg (by positivity : 0 ≤ 4 * C) (show 0 ≤ (2 * B) ^ L by positivity)]
  apply hcore.trans
  calc
    _ = S ^ L / h ^ L * (2 * (K * (H + (2 * B) ^ L) + 4 * C * V)) := by dsimp [K]; ring
    _ ≤ (Z ^ L * Real.exp 2) / h ^ L * ((2 * (K + 4 * C + 1)) * (H + Ccur + V0 + (2 * B) ^ L)) :=
      mul_le_mul (div_le_div_of_nonneg_right hpow' (by positivity)) hnum (by positivity) (by positivity)
    _ = _ := by dsimp [D, V0]; ring

#print axioms single_weight_scalar_remainder_summand
#print axioms actual_one_genus_small_exponential_row
end WP.HigherOrder.V5
