import Papers.WP.Proof.HigherOrder.V5MergerLowerOrderBridge

/-! A genuine actual merger atom from the already proved C1 coefficient
producer and strict previous-order actual induction hypotheses. This is an
internal induction step, not the missing all-order remainder producer. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma coefficient_scale_le_exponential_parent (M Mc A a : ℝ) (p L i : ℕ)
    (hMc : 0 ≤ Mc) (ha : 0 < a) (haA : a ≤ A)
    (hMcM : Mc * A ≤ M) (hi : i ≤ L) :
    (p - 1 : ℕ) + Mc * i ≤ exponentialOrderScale M a p L := by
  have hMa : Mc * a ≤ M := (mul_le_mul_of_nonneg_left haA hMc).trans hMcM
  have hM : 0 ≤ M := (mul_nonneg hMc ha.le).trans hMa
  have hiR : (i : ℝ) ≤ L := by exact_mod_cast hi
  have hpR : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.sub_le p 1)
  have hx : Mc * i ≤ M * L / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      Mc * i * a = (Mc * a) * i := by ring
      _ ≤ M * i := mul_le_mul_of_nonneg_right hMa (Nat.cast_nonneg i)
      _ ≤ M * L := mul_le_mul_of_nonneg_left hiR hM
  unfold exponentialOrderScale
  linarith

lemma actual_merger_atom_of_lower_exponential_stages (P : PsiTheory) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ σ₀ : ℝ, 0 < σ₀ → σ₀ < Real.log ρ →
      ∃ C B Mc : ℝ, 0 < C ∧ 0 < B ∧ 0 < Mc ∧
      ∀ M A σ₁ a : ℝ, 0 < A → 2 * A ≤ M → Mc * A ≤ M → σ₀ ≤ σ₁ →
      0 < a → a ≤ A → ∀ g p L : ℕ, 2 ≤ g → 2 ≤ p → 2 ≤ L →
      ∀ d : List ℕ, d.length = p - 1 → ∀ κ Y : ℝ,
      (L : ℝ) / (complexity g p : ℝ) ≤ κ → Y ∈ Icc (0 : ℝ) y₀ →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
        ExponentialRemainderStage P M A σ₁ s q (E q)) →
      let Z := exponentialOrderScale M a p L
      let β := σ₁ + a * (L - 1 : ℕ) / L
      let B' := 2 * max (2 * max B 1) 1
      |(W P g (p - 1) Y / W P g p Y) * profile P g d Y -
        truncationValue (PowerSeries.C (WP.A Y) * complexityShift 1
          (PowerSeries.X * (formalCusp P Y (p - 1) * formalProfile P Y d))) L
          (1 / (complexity g p : ℝ))| ≤
        |WP.A Y| * Real.exp (2 * κ + 1) * (1 + C + 2 * C ^ 2) * Z ^ (L - 1) /
          (complexity g p : ℝ) ^ L * Real.exp (β * d.sum) *
          (E (L - 1) + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L) := by
  obtain ⟨ρ, hρ, hcoeff⟩ := canonical_real_gevrey_one_coefficients P
  refine ⟨ρ, hρ, ?_⟩
  intro σ₀ hσ₀ hσgap
  obtain ⟨C, B, Mc, hC, hB, hMc, hprof, hscalar⟩ := hcoeff σ₀ hσ₀ hσgap
  refine ⟨C, B, Mc, hC, hB, hMc, ?_⟩
  intro M A σ₁ a hA hAM hMcM hσσ ha haA g p L hg hp hL d hd κ Y hκ hY E hE hprev
  dsimp only
  have hM : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hZ : (L : ℝ) ≤ exponentialOrderScale M a p L := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ exponentialOrderScale M a p L := exponentialOrderScale_nonneg hM ha _ _
  have hβ : σ₀ ≤ σ₁ + a * (L - 1 : ℕ) / L := by
    have hx : 0 ≤ a * (L - 1 : ℕ) / L := by positivity
    linarith
  have hβ0 : 0 ≤ σ₁ + a * (L - 1 : ℕ) / L := hσ₀.le.trans hβ
  have hED : 1 ≤ Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) :=
    Real.one_le_exp (mul_nonneg hβ0 (Nat.cast_nonneg _))
  obtain ⟨hcusp, hprofile⟩ := merger_child_lower_order_exponential_bounds P M A σ₁ a hM ha haA
    g p L hg hp hL d hd Y hY E hE hprev
  have hknown (i : ℕ) (hi : i ≤ L - 1) :
      ((p - 1 : ℕ) : ℝ) + Mc * i ≤ exponentialOrderScale M a p L :=
    coefficient_scale_le_exponential_parent M Mc A a p L i hMc.le ha haA hMcM (by omega)
  have hcc (i : ℕ) (hi : i ≤ L - 1) :
      |PowerSeries.coeff i (formalCusp P Y (p - 1))| ≤ C * B ^ i * exponentialOrderScale M a p L ^ i := by
    have hs := (le_add_of_nonneg_right (abs_nonneg (genusCoefficient P Y (p - 1) i))).trans
      (hscalar i (p - 1) (by omega) Y hY)
    have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ ((p - 1 : ℕ) : ℝ) + Mc * i) (hknown i hi) i
    simpa only [formalCusp, PowerSeries.coeff_mk] using
      hs.trans (mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ C * B ^ i))
  have hcp (i : ℕ) (hi : i ≤ L - 1) :
      |PowerSeries.coeff i (formalProfile P Y d)| ≤
        C * B ^ i * exponentialOrderScale M a p L ^ i *
          Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) := by
    have hb := hprof i d Y hY
    rw [hd] at hb
    have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ ((p - 1 : ℕ) : ℝ) + Mc * i) (hknown i hi) i
    have he : Real.exp (σ₀ * d.sum) ≤ Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))
    have hterm := mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ C * B ^ i)
    have hbase0 : 0 ≤ C * B ^ i * exponentialOrderScale M a p L ^ i := by positivity
    simpa only [formalProfile, PowerSeries.coeff_mk] using
      hb.trans (mul_le_mul hterm he (Real.exp_pos _).le hbase0)
  exact actual_merger_atom_geometric_prefix P g p L hg hp hL d hd
    (exponentialOrderScale M a p L) κ C B
    (Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum)) hZ hκ hC hB hED Y hY
    (E (L - 1)) (hE _) E hE hcusp hprofile hcc hcp

#print axioms coefficient_scale_le_exponential_parent
#print axioms actual_merger_atom_of_lower_exponential_stages
end WP.HigherOrder.V5
