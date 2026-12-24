import Papers.WP.Proof.HigherOrder.V5HandleSingleWeightAlgebra

/-! The actual handle atom keeps the shifted child cusp/profile product and
its unshifted parent genus factor. Only strict lower-order actual errors
and independently proved coefficient/kernel inputs are consumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_handle_atom_from_known_coefficients
    (P : PsiTheory) (C B Mc σ₀ A₀ G₀ : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hMc : 0 < Mc) (hσ₀ : 0 < σ₀) (hA₀ : 0 < A₀) (hG₀ : 0 < G₀)
    (hprof : ∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ₀ * d.sum))
    (hscalar : ∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i)
    (hAb : ∀ Y ∈ Icc (0 : ℝ) y₀, |WP.A Y| ≤ A₀)
    (hGb : ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀, |genusCorrection P g p Y| ≤ G₀)
    (M A σ₁ a : ℝ) (hA : 0 < A) (hAM : 2 * A ≤ M) (hMcM : Mc * A ≤ M)
    (hσσ : σ₀ ≤ σ₁) (ha : 0 < a) (haA : a ≤ A)
    (g p L : ℕ) (hg : 3 ≤ g) (hp : 1 ≤ p) (hL : 2 ≤ L)
    (d : List ℕ) (hd : d.length = p + 1) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hκ : (L : ℝ) / (complexity g p : ℝ) ≤ 1)
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s q (E q)) :
    let Z := exponentialOrderScale M a p L
    let β := σ₁ + a * (L - 1 : ℕ) / L
    let B' := 2 * max (2 * max B 1) 1
    let Da := 2 * A₀ * Real.exp 3 * (1 + C + 2 * C ^ 2)
    let Cf := 2 * A₀ * (2 * C ^ 2)
    |2 * (W P (g - 1) (p + 1) Y / W P g p Y) * profile P (g - 1) d Y -
      truncationValue ((PowerSeries.C (2 * WP.A Y) * complexityShift 1
        (PowerSeries.X * (formalCusp P Y (p + 1) * formalProfile P Y d))) * formalGenus P Y p) L
        (1 / (complexity g p : ℝ))| ≤
      ((G₀ * Da + Cf) * Real.exp 1) * Z ^ (L - 1) / (complexity g p : ℝ) ^ L * Real.exp (β * d.sum) *
        (E (L - 1) + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L) := by
  let Z := exponentialOrderScale M a p L
  let S := Z + 2
  let β := σ₁ + a * (L - 1 : ℕ) / L
  let ED := Real.exp (β * d.sum)
  let Bp := 2 * max B 1
  let B' := 2 * max Bp 1
  let Q := E (L - 1) + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L
  let Da := 2 * A₀ * Real.exp 3 * (1 + C + 2 * C ^ 2)
  let Cf := 2 * A₀ * (2 * C ^ 2)
  let h : ℝ := complexity g p
  let F := PowerSeries.C (2 * WP.A Y) * complexityShift 1
    (PowerSeries.X * (formalCusp P Y (p + 1) * formalProfile P Y d))
  let x := 2 * (W P (g - 1) (p + 1) Y / W P (g - 1) (p + 2) Y) * profile P (g - 1) d Y
  have hM : 0 < M := by linarith
  have haM : a ≤ M := by linarith
  have hZL : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM.le ha _ _
  have hS0 : 0 ≤ S := by dsimp [S]; linarith
  have hS1 : 1 ≤ S := by dsimp [S]; linarith
  have hh : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hED : 0 < ED := Real.exp_pos _
  have hB' : 2 ≤ B' := by dsimp [B']; linarith [le_max_right Bp 1]
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg (add_nonneg (hE _) (Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _)))) (by positivity)
  have hDa : 0 < Da := by dsimp [Da]; positivity
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  have hc : complexity (g - 1) (p + 2) = complexity g p := by unfold complexity; omega
  have hpn : p + 2 - 1 = p + 1 := by omega
  have hscale : exponentialOrderScale M a (p + 2) L = S := by
    dsimp [S, Z, exponentialOrderScale]
    push_cast
    ring
  have hb := actual_merger_atom_from_known_coefficients P C B Mc σ₀ hC hB hMc hσ₀ hprof hscalar
    M A σ₁ a hA hAM hMcM hσσ ha haA (g - 1) (p + 2) L (by omega) (by omega) hL d
    (by simpa only [hpn] using hd) 1 Y (by simpa only [hc] using hκ) hY E hE hprev
  simp only [hc, hpn, hscale] at hb
  norm_num only at hb
  have hF2 : F = PowerSeries.C 2 * (PowerSeries.C (WP.A Y) * complexityShift 1
      (PowerSeries.X * (formalCusp P Y (p + 1) * formalProfile P Y d))) := by
    dsimp [F]
    rw [map_mul]
    ring
  have hx : |x - truncationValue F L (1 / h)| ≤ (Da * Q * ED) * S ^ (L - 1) / h ^ L := by
    have heq : x - truncationValue F L (1 / h) = 2 *
        ((W P (g - 1) (p + 1) Y / W P (g - 1) (p + 2) Y) * profile P (g - 1) d Y -
          truncationValue (PowerSeries.C (WP.A Y) * complexityShift 1
            (PowerSeries.X * (formalCusp P Y (p + 1) * formalProfile P Y d))) L (1 / h)) := by
      rw [hF2, truncationValue_C_mul]
      dsimp [x]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
    let U := Real.exp 3 * (1 + C + 2 * C ^ 2) * S ^ (L - 1) / h ^ L * ED * Q
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have ha2 := mul_le_mul_of_nonneg_right (hAb Y hY) hU
    apply hb2.trans
    convert mul_le_mul_of_nonneg_left ha2 (by norm_num : (0 : ℝ) ≤ 2) using 1 <;>
      dsimp [U, Da, Q, ED, β, B', Bp, h] <;> ring
  have hβ : σ₀ ≤ β := by
    dsimp [β]
    have ht : 0 ≤ a * (L - 1 : ℕ) / L := by positivity
    linarith
  have hknown (i : ℕ) (hi : i ≤ L - 1) : (p + 1 : ℕ) + Mc * i ≤ S := by
    have hn := coefficient_scale_le_exponential_parent M Mc A a (p + 2) L i hMc.le ha haA hMcM (by omega)
    simpa only [hpn, hscale] using hn
  have hcc (i : ℕ) (hi : i ≤ L - 1) : |PowerSeries.coeff i (formalCusp P Y (p + 1))| ≤ C * B ^ i * S ^ i := by
    have hs := (le_add_of_nonneg_right (abs_nonneg (genusCoefficient P Y (p + 1) i))).trans (hscalar i (p + 1) (by omega) Y hY)
    have hw := pow_le_pow_left₀ (by positivity : 0 ≤ (p + 1 : ℕ) + Mc * i) (hknown i hi) i
    simpa only [formalCusp, PowerSeries.coeff_mk] using hs.trans (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C * B ^ i))
  have hcp (i : ℕ) (hi : i ≤ L - 1) : |PowerSeries.coeff i (formalProfile P Y d)| ≤ C * B ^ i * S ^ i * ED := by
    have hs := hprof i d (by omega) Y hY
    rw [hd] at hs
    have hw := pow_le_pow_left₀ (by positivity : 0 ≤ (p + 1 : ℕ) + Mc * i) (hknown i hi) i
    have he : Real.exp (σ₀ * d.sum) ≤ ED := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))
    simpa only [formalProfile, PowerSeries.coeff_mk] using hs.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C * B ^ i)) he (Real.exp_pos _).le (by positivity))
  have hFcoef (i : ℕ) (hi : i < L - 1) : |PowerSeries.coeff (i + 1) F| ≤ (Cf * ED) * B' ^ i * S ^ i := by
    have hprod (j : ℕ) (hj : j ≤ i) :
        |PowerSeries.coeff j (formalCusp P Y (p + 1) * formalProfile P Y d)| ≤ (2 * C ^ 2 * ED) * Bp ^ j * S ^ j := by
      have ht := product_coeff_single_weight_degree_bound _ _ j C B S ED hC.le hB.le hS0 hED
        (fun k hk => hcc k (by omega)) (fun k hk => hcp k (by omega))
      simpa only [Bp, mul_assoc, mul_comm, mul_left_comm] using ht
    have hshift := complexityShift_one_X_coeff_single_weight _ i (2 * C ^ 2 * ED) Bp S (by positivity) (by dsimp [Bp]; positivity) hS1 hprod
    have hAc : |2 * WP.A Y| ≤ 2 * A₀ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hAb Y hY) (by norm_num)
    dsimp only [F]
    rw [PowerSeries.coeff_C_mul, abs_mul]
    convert mul_le_mul hAc hshift (abs_nonneg _) (by positivity : 0 ≤ 2 * A₀) using 1; dsimp [Cf, B']; ring
  have hF0 : PowerSeries.coeff 0 F = 0 := by
    dsimp [F]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
      complexityShift_constant, PowerSeries.constantCoeff_X, zero_mul, mul_zero]
  have hgenus (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L - 1) :
      |genusCorrection P g p Y - truncationValue (formalGenus P Y p) q (1 / h)| ≤ E q * S ^ q / h ^ q := by
    have ht := genus_lower_order_exponential_parent_bound P M A σ₁ a hM.le ha haA g p L (by omega) hp hL Y hY E hE hprev q hq hqL
    have hw := pow_le_pow_left₀ hZ0 (show Z ≤ S by dsimp [S]; linarith) q
    exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (hE q)) (pow_nonneg hh.le q))
  have hraw := zero_constant_product_single_weight_step x (genusCorrection P g p Y) F (formalGenus P Y p) L hL S h
    (Da * Q * ED) (Cf * ED) B' G₀ E hS0 hh (by positivity) (by positivity) (by positivity) hG₀.le hE hF0
    (hGb g p hp (by unfold Stable; omega) Y hY) hx hFcoef hgenus
  have hconv : (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) ≤ Q := by
    dsimp [Q]
    linarith [hE (L - 1), pow_nonneg (show 0 ≤ B' by linarith) L]
  have hbracket : G₀ * (Da * Q * ED) + (Cf * ED) * (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) ≤
      (G₀ * Da + Cf) * ED * Q := by
    have ht := mul_le_mul_of_nonneg_left hconv (mul_nonneg hCf.le hED.le)
    nlinarith only [ht]
  have hraw' : |x * genusCorrection P g p Y - truncationValue (F * formalGenus P Y p) L (1 / h)| ≤
      (G₀ * Da + Cf) * S ^ (L - 1) / h ^ L * ED * Q := by
    exact hraw.trans ((mul_le_mul_of_nonneg_left hbracket (by positivity : 0 ≤ S ^ (L - 1) / h ^ L)).trans_eq (by ring))
  have hExp : Real.exp (2 * a / M) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hM).mpr (by linarith))
  have hpow := (parent_add_two_pow_bound (p := p) hM ha (show 1 ≤ L by omega) (show L - 1 ≤ L by omega)).trans
    (mul_le_mul_of_nonneg_left hExp (pow_nonneg hZ0 _))
  have hscaled : (G₀ * Da + Cf) * S ^ (L - 1) / h ^ L * ED * Q ≤
      ((G₀ * Da + Cf) * Real.exp 1) * Z ^ (L - 1) / h ^ L * ED * Q := by
    calc
      _ = ((G₀ * Da + Cf) / h ^ L * ED * Q) * S ^ (L - 1) := by ring
      _ ≤ ((G₀ * Da + Cf) / h ^ L * ED * Q) * (Z ^ (L - 1) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hactual : 2 * (W P (g - 1) (p + 1) Y / W P g p Y) * profile P (g - 1) d Y = x * genusCorrection P g p Y := by
    have hn : W P (g - 1) (p + 2) Y ≠ 0 := (W_pos P (g - 1) (p + 2) (by omega) (by unfold Stable; omega) Y hY).ne'
    have hpw : W P g p Y ≠ 0 := (W_pos P g p hp (by unfold Stable; omega) Y hY).ne'
    rw [genusCorrection_of_pos P g p Y (by omega)]
    dsimp [x]
    field_simp [hn, hpw]
  rw [hactual]
  exact hraw'.trans hscaled

#print axioms actual_handle_atom_from_known_coefficients
end WP.HigherOrder.V5
