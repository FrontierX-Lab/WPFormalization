import Papers.WP.Proof.HigherOrder.V5ActualRemainderBounds
import Papers.WP.Proof.HigherOrder.V5MergerGeometricPrefix
import Papers.WP.Proof.HigherOrder.V5ActualLargeWeight

/-! Actual merger children evaluated using strictly lower-order four-stage
induction hypotheses. The exponent a*q/L is always positive; the common
parent weight is p+ML/a. No completed operator or all-order bound is assumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma small_exponential_weight_genus_two (g p L : ℕ) (M a δ₀ : ℝ)
    (hM : 0 ≤ M) (ha : 0 < a) (hh : 1 ≤ complexity g p)
    (hδ₀ : δ₀ ≤ 1)
    (hsmall : exponentialOrderScale M a p L / (complexity g p : ℝ) < δ₀) :
    2 ≤ g := by
  have hhR : (0 : ℝ) < complexity g p := by exact_mod_cast (show 0 < complexity g p by omega)
  have hpZ : (p : ℝ) ≤ exponentialOrderScale M a p L := by
    unfold exponentialOrderScale
    exact le_add_of_nonneg_right (by positivity)
  have hpH : (p : ℝ) < complexity g p := by
    have hz := (div_lt_iff₀ hhR).mp (hsmall.trans_le hδ₀)
    linarith
  have hpHNat : p < complexity g p := by exact_mod_cast hpH
  unfold complexity at hpHNat
  omega

lemma merger_child_lower_order_exponential_bounds
    (P : PsiTheory) (M A σ₁ a : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (haA : a ≤ A)
    (g p L : ℕ) (hg : 2 ≤ g) (hp : 2 ≤ p) (hL : 2 ≤ L)
    (d : List ℕ) (hd : d.length = p - 1) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s q (E q)) :
    let Z := exponentialOrderScale M a p L
    let β := σ₁ + a * (L - 1 : ℕ) / L
    |cuspCorrection P g (p - 1) Y - truncationValue (formalCusp P Y (p - 1)) (L - 1)
        (1 / ((complexity g p : ℝ) - 1))| ≤
      E (L - 1) * Z ^ (L - 1) / ((complexity g p : ℝ) - 1) ^ (L - 1) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ L - 1 →
      |profile P g d Y - truncationValue (formalProfile P Y d) q
        (1 / ((complexity g p : ℝ) - 1))| ≤
      (E q * Real.exp (β * d.sum)) * Z ^ q / ((complexity g p : ℝ) - 1) ^ q := by
  dsimp only
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hchild : (complexity g (p - 1) : ℝ) = (complexity g p : ℝ) - 1 := by
    have hn : complexity g (p - 1) + 1 = complexity g p := by unfold complexity; omega
    have hr : (complexity g (p - 1) : ℝ) + 1 = complexity g p := by exact_mod_cast hn
    linarith
  have hchild0 : (0 : ℝ) < (complexity g p : ℝ) - 1 := by
    have hh : (0 : ℝ) < complexity g (p - 1) := by
      exact_mod_cast (show 0 < complexity g (p - 1) by unfold complexity; omega)
    linarith
  have hstate : Stable g (p - 1) := by unfold Stable; omega
  have hscale (q : ℕ) (hq : 1 ≤ q) (hqL : q < L) :
      exponentialOrderScale M (a * q / L) (p - 1) q ≤ exponentialOrderScale M a p L := by
    rw [child_exponent_scale_identity ha hq hqL]
    exact exponentialOrderScale_mono hM ha (Nat.sub_le p 1) le_rfl
  have hap (q : ℕ) (hq : 1 ≤ q) (hqL : q < L) : 0 < a * q / L ∧ a * q / L ≤ A := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hqR : (q : ℝ) ≤ L := by exact_mod_cast hqL.le
    refine ⟨div_pos (mul_pos ha hq0) hL0, ?_⟩
    exact ((div_le_iff₀ hL0).mpr (mul_le_mul_of_nonneg_left hqR ha.le)).trans haA
  constructor
  · have hq : 1 ≤ L - 1 := by omega
    have hqL : L - 1 < L := by omega
    obtain ⟨hap0, hapA⟩ := hap (L - 1) hq hqL
    have hc := hprev (L - 1) hq hqL 1
    change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A (L - 1) (E (L - 1)) at hc
    have hb := hc (a * (L - 1 : ℕ) / L) hap0 hapA g (p - 1) trivial (by omega) hstate
      (by unfold complexity; omega) Y hY
    rw [hchild] at hb
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM hap0 _ _) (hscale _ hq hqL) _) (hE _))
      (pow_nonneg hchild0.le _))
  · intro q hq hqL
    have hqLt : q < L := by omega
    obtain ⟨hap0, hapA⟩ := hap q hq hqLt
    have hc := hprev q hq hqLt 0
    change ExponentialProfileRemainderBound P M A σ₁ q (E q) at hc
    have hb := hc (a * q / L) hap0 hapA g d (by omega) (by simpa only [hd] using hstate)
      (by rw [hd]; unfold complexity; omega) Y hY
    rw [hd, hchild] at hb
    have hqR : (q : ℝ) ≤ (L - 1 : ℕ) := by exact_mod_cast hqL
    have he : Real.exp ((σ₁ + a * q / L) * d.sum) ≤
        Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hx := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqR ha.le) hL0.le
      linarith
    have hpw := pow_le_pow_left₀ (exponentialOrderScale_nonneg hM hap0 _ _) (hscale q hq hqLt) q
    have hbase := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (hE q)) (pow_nonneg hchild0.le q)
    have hbase0 : 0 ≤ E q * exponentialOrderScale M a p L ^ q /
        ((complexity g p : ℝ) - 1) ^ q :=
      div_nonneg (mul_nonneg (hE q) (pow_nonneg (exponentialOrderScale_nonneg hM ha _ _) q))
        (pow_nonneg hchild0.le q)
    exact hb.trans ((mul_le_mul hbase he (Real.exp_pos _).le hbase0).trans_eq (by ring))

#print axioms small_exponential_weight_genus_two
#print axioms merger_child_lower_order_exponential_bounds
end WP.HigherOrder.V5
