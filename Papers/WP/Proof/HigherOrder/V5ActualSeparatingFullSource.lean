import Papers.WP.Proof.HigherOrder.V5ActualSeparatingLowPath
import Papers.WP.Proof.HigherOrder.V5SeparatingTailForcing

/-! Exact full original finite half-source, including central topologies.
The independently proved true linear tail forcing is called internally. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def separatingFiniteOperatorResidual (P : PsiTheory) (g t : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (deficit g (t :: d) + 1), weight Y l *
    ((1 / 2 : ℝ) * (∑ u ∈ Finset.range (t + l - 1), ∑ j ∈ Finset.range (g + 1),
      ∑ I ∈ (Finset.range d.length).powerset, secondSeparatingTerm P g (t + l) d u j I Y))) -
    truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) t d) L z

def separatingCoordinatePathResidual (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
    separatingFiniteOperatorResidual P g ((beforeCoordinate d i t)[i]!) ((beforeCoordinate d i t).eraseIdx i) Y L z

lemma separating_finite_operator_residual_low_central (P : PsiTheory) (g t L : ℕ) (d : List ℕ)
    (hL : 2 ≤ L) (hg : L + 1 < g) (Y z : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    separatingFiniteOperatorResidual P g t d Y L z =
      (recursiveSeparatingWeightedLow P g t L d Y -
        truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) t d) L z) +
        recursiveSeparatingWeightedCentral P g t L d Y := by
  unfold separatingFiniteOperatorResidual
  rw [recursiveSeparating_full_source_prefix_of_genus P g t L d hL hg Y hY]
  unfold recursiveSeparatingWeightedCentral
  ring

lemma separating_coordinate_path_low_central (P : PsiTheory) (g L : ℕ) (d : List ℕ)
    (hL : 2 ≤ L) (hg : L + 1 < g) (Y z : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    separatingCoordinatePathResidual P g d Y L z = separatingLowCoordinatePathResidual P g d Y L z +
      ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        recursiveSeparatingWeightedCentral P g ((beforeCoordinate d i t)[i]!) L ((beforeCoordinate d i t).eraseIdx i) Y := by
  unfold separatingCoordinatePathResidual separatingLowCoordinatePathResidual
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  exact separating_finite_operator_residual_low_central P g _ L _ hL hg Y z hY

lemma actual_separating_coordinate_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ C B M₀ δ₀ : ℝ, 0 < C ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) < δ₀ →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      |separatingCoordinatePathResidual P g d Y L (1 / (complexity g d.length : ℝ))| ≤
        C * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) *
          ((∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0) + B ^ L) := by
  obtain ⟨Cl, Bl, Mp, hCl, hBl, hMp, hlow⟩ := actual_separating_low_coordinate_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  have hσ₁ : 0 < σ₁ := hσ₀.trans_le hσσ
  obtain ⟨Cc, Bc, δc, hCc, hBc, hδc, _hδc1, hcentral⟩ := separating_central_path_linear_forcing P A σ₁ hσ₁
  let B := max Bl Bc
  let M₀ := max Mp (2 * A)
  let δ₀ := min (1 / 2) δc
  have hB : 2 ≤ B := hBl.trans (le_max_left _ _)
  refine ⟨Cl + Cc, B, M₀, δ₀, by positivity, hB, hMp.trans (le_max_left _ _), by dsimp [δ₀]; positivity,
    min_le_left _ _, ?_⟩
  intro M hM a ha haA L hL E hE hprev g d hd hs hh hsmall Y hY
  have hMpM : Mp ≤ M := (le_max_left _ _).trans hM
  have hAM : 2 * A ≤ M := (le_max_right _ _).trans hM
  have hM2 : 2 ≤ M := hMp.trans hMpM
  have hM0 : 0 ≤ M := by linarith
  let Z := exponentialOrderScale M a d.length L
  let h : ℝ := complexity g d.length
  let Q := (∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0) + B ^ L
  let F := Z ^ L / h ^ L * Real.exp ((σ₁ + a) * d.sum)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g d.length by omega)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsmall2 : Z / h < 1 / 2 := hsmall.trans_le (min_le_left _ _)
  have hsmallc : Z / h < δc := hsmall.trans_le (min_le_right _ _)
  have hQ0 : 0 ≤ ∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0 := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact mul_nonneg (by positivity) (hE _)
    · exact le_rfl
  have hQl : (∑ k ∈ Finset.range L, if 2 ≤ k then Bl ^ k * E (L - k) else 0) + Bl ^ L ≤ Q := by
    apply add_le_add _ (pow_le_pow_left₀ (by linarith) (le_max_left _ _) L)
    apply Finset.sum_le_sum
    intro k hk
    split_ifs
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left _ _) k) (hE _)
    · exact le_rfl
  have hQc : Bc ^ L ≤ Q := (pow_le_pow_left₀ hBc.le (le_max_right _ _) L).trans (le_add_of_nonneg_left hQ0)
  have hl := hlow M hMpM a ha haA L hL E hE hprev g d hd hs hh hsmall2 Y hY
  have hl' : |separatingLowCoordinatePathResidual P g d Y L (1 / h)| ≤ Cl * F * Q := by
    have ht := mul_le_mul_of_nonneg_left hQl (mul_nonneg hCl.le hF)
    apply hl.trans
    convert ht using 1; dsimp [F]; ring
  have hc := hcentral M hM2 hAM a ⟨ha, haA⟩ g L d hd hs hL hsmallc Y hY
  have he : Real.exp (σ₁ * d.sum) ≤ Real.exp ((σ₁ + a) * d.sum) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hc' : |∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      recursiveSeparatingWeightedCentral P g ((beforeCoordinate d i t)[i]!) L ((beforeCoordinate d i t).eraseIdx i) Y| ≤ Cc * F * Q := by
    apply hc.trans
    calc
      _ ≤ Cc * Bc ^ L * Z ^ L / h ^ L * Real.exp ((σ₁ + a) * d.sum) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ Cc * F * Q := by
        have ht := mul_le_mul_of_nonneg_left hQc (mul_nonneg hCc.le hF)
        convert ht using 1; dsimp [F]; ring
  have hg := linear_weight_parent_genus_large g d.length L M A a hAM ha haA hh hsmall2
  rw [separating_coordinate_path_low_central P g L d hL hg Y (1 / h) hY]
  exact (abs_add_le _ _).trans ((add_le_add hl' hc').trans_eq (by dsimp [F]; ring))

#print axioms separating_finite_operator_residual_low_central
#print axioms separating_coordinate_path_low_central
#print axioms actual_separating_coordinate_exponential_row
end WP.HigherOrder.V5
