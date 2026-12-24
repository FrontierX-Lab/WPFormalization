import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.HigherOrder.LargeWeightRemainder

/-! The genuine large-weight region in the exponential degree norm. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma canonical_real_gevrey_one_coefficients (P : PsiTheory) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ σ : ℝ, 0 < σ → σ < Real.log ρ →
      ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 < M ∧
      (∀ j : ℕ, ∀ d : List ℕ, ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profileCoefficient P Y d j| ≤ C * B ^ j * (d.length + M * j) ^ j * Real.exp (σ * d.sum)) ∧
      (∀ j p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCoefficient P Y p j| + |genusCoefficient P Y p j| ≤ C * B ^ j * (p + M * j) ^ j) := by
  obtain ⟨Ω, R, ρ, hΩ, hΩv, hcover, hρ, hR, hphys, hhol, hnorm⟩ := common_complex_gevrey_one_coefficients P
  refine ⟨ρ, hρ, ?_⟩
  intro σ hσ hgap
  obtain ⟨C, B, M, hC, hB, hM, hp, hs⟩ := hnorm σ hσ hgap
  refine ⟨C, B, M, hC, hB, hM, ?_, ?_⟩
  · intro j d Y hY
    have hh := hp j d (Y : ℂ) (hcover Y hY)
    rw [(hphys Y hY j).1 d, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  · intro j p hp Y hY
    have hh := hs j p hp (Y : ℂ) (hcover Y hY)
    rw [(hphys Y hY j).2.1 p, (hphys Y hY j).2.2 p, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hh
    exact hh

lemma single_weight_truncation_term_bound (u C B M h : ℝ) (p L j : ℕ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) (hh : 0 < h) (hj : j ≤ L)
    (hu : |u| ≤ C * B ^ j * (p + M * j) ^ j) :
    |u / h ^ j| ≤ C * B ^ j * (((p : ℝ) + M * L) / h) ^ j := by
  have hmono : (p : ℝ) + M * j ≤ (p : ℝ) + M * L := by
    have hm := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ L by exact_mod_cast hj) hM
    linarith
  rw [abs_div, abs_of_pos (pow_pos hh j), div_pow]
  exact (div_le_div_of_nonneg_right hu (pow_nonneg hh.le _)).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmono j)
      (mul_nonneg hC (pow_nonneg hB _))) (pow_nonneg hh.le _)).trans_eq (by ring))

lemma finite_expansion_large_weight_exponential (x : ℝ) (a : ℕ → ℝ) (L : ℕ)
    (X C B δ₀ δ E : ℝ) (hX : 0 ≤ X) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) (hE : 1 ≤ E) (hx : |x| ≤ X)
    (ha : ∀ j : ℕ, j < L → |a j| ≤ C * B ^ j * δ ^ j * E) :
    |x - ∑ j ∈ Finset.range L, a j| ≤ (X + C) * (2 * max B δ₀⁻¹) ^ L * δ ^ L * E := by
  have hE0 : 0 < E := by linarith
  have hx' : |x / E| ≤ X := by
    rw [abs_div, abs_of_pos hE0]
    exact (div_le_iff₀ hE0).mpr (hx.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE hX))
  have ha' (j : ℕ) (hj : j < L) : |a j / E| ≤ C * B ^ j * δ ^ j := by
    rw [abs_div, abs_of_pos hE0]
    exact (div_le_iff₀ hE0).mpr (ha j hj)
  have hb := finite_expansion_large_weight_bound (x / E) (fun j => a j / E) L X C B δ₀ δ hX hC hB hδ₀ hδ hx' ha'
  have heq : x - ∑ j ∈ Finset.range L, a j = (x / E - ∑ j ∈ Finset.range L, a j / E) * E := by
    rw [← Finset.sum_div]
    field_simp
  rw [heq, abs_mul, abs_of_pos hE0]
  exact mul_le_mul_of_nonneg_right hb hE0.le

lemma profile_large_weight_exponential_from_coefficients (P : PsiTheory)
    (σ C B M δ₀ : ℝ) (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hcoef : ∀ j : ℕ, ∀ d : List ℕ, ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profileCoefficient P Y d j| ≤ C * B ^ j * (d.length + M * j) ^ j * Real.exp (σ * d.sum))
    (g L : ℕ) (d : List ℕ) (hd : 1 ≤ d.length) (hs : Stable g d.length) (hh : 1 ≤ complexity g d.length)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hδ : δ₀ ≤ ((d.length : ℝ) + M * L) / (complexity g d.length : ℝ)) :
    |profile P g d Y - ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
      (1 + C) * (2 * max B δ₀⁻¹) ^ L * ((d.length : ℝ) + M * L) ^ L /
        (complexity g d.length : ℝ) ^ L * Real.exp (σ * d.sum) := by
  have hhR : (0 : ℝ) < complexity g d.length := by exact_mod_cast (show 0 < complexity g d.length by omega)
  obtain ⟨hn, hu⟩ := (profile_monotone P g d hs 0 (by omega) Y hY).2
  have hp : |profile P g d Y| ≤ 1 := by simpa only [abs_of_nonneg hn] using hu
  have hE : 1 ≤ Real.exp (σ * d.sum) := Real.one_le_exp (by positivity)
  have hterm (j : ℕ) (hj : j < L) :
      |profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
      C * B ^ j * (((d.length : ℝ) + M * L) / (complexity g d.length : ℝ)) ^ j * Real.exp (σ * d.sum) := by
    have hc := hcoef j d Y hY
    have hc' : |profileCoefficient P Y d j| ≤ (C * Real.exp (σ * d.sum)) * B ^ j * (d.length + M * j) ^ j :=
      hc.trans_eq (by ring)
    exact (single_weight_truncation_term_bound _ (C * Real.exp (σ * d.sum)) B M _ d.length L j
      (by positivity) hB hM hhR hj.le hc').trans_eq (by ring)
  have hb := finite_expansion_large_weight_exponential (profile P g d Y)
    (fun j => profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j) L
    1 C B δ₀ (((d.length : ℝ) + M * L) / (complexity g d.length : ℝ)) (Real.exp (σ * d.sum))
    (by norm_num) hC hB hδ₀ hδ hE hp hterm
  simpa only [div_pow, mul_div_assoc] using hb

lemma scalar_large_weight_exponential_from_coefficients (P : PsiTheory)
    (C B M δ₀ X : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀) (hX : 0 ≤ X)
    (hbound : ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y| + |genusCorrection P g p Y| ≤ X)
    (hcoef : ∀ j p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p j| + |genusCoefficient P Y p j| ≤ C * B ^ j * (p + M * j) ^ j)
    (g p L : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (hh : 1 ≤ complexity g p)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hδ : δ₀ ≤ ((p : ℝ) + M * L) / (complexity g p : ℝ)) :
    |cuspCorrection P g p Y - ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ) ^ j| +
    |genusCorrection P g p Y - ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ) ^ j| ≤
      (2 * (X + C)) * (2 * max B δ₀⁻¹) ^ L * ((p : ℝ) + M * L) ^ L / (complexity g p : ℝ) ^ L := by
  have hhR : (0 : ℝ) < complexity g p := by exact_mod_cast (show 0 < complexity g p by omega)
  have hc (j : ℕ) : |cuspCoefficient P Y p j| ≤ C * B ^ j * (p + M * j) ^ j :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hcoef j p hp Y hY)
  have hg (j : ℕ) : |genusCoefficient P Y p j| ≤ C * B ^ j * (p + M * j) ^ j :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hcoef j p hp Y hY)
  have hcX : |cuspCorrection P g p Y| ≤ X :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound g p hp hs Y hY)
  have hgX : |genusCorrection P g p Y| ≤ X :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound g p hp hs Y hY)
  have hcu := finite_expansion_large_weight_bound (cuspCorrection P g p Y)
    (fun j => cuspCoefficient P Y p j / (complexity g p : ℝ) ^ j) L X C B δ₀
    (((p : ℝ) + M * L) / (complexity g p : ℝ)) hX hC hB hδ₀ hδ hcX
    (fun j hj => single_weight_truncation_term_bound _ C B M _ p L j hC hB hM hhR hj.le (hc j))
  have hge := finite_expansion_large_weight_bound (genusCorrection P g p Y)
    (fun j => genusCoefficient P Y p j / (complexity g p : ℝ) ^ j) L X C B δ₀
    (((p : ℝ) + M * L) / (complexity g p : ℝ)) hX hC hB hδ₀ hδ hgX
    (fun j hj => single_weight_truncation_term_bound _ C B M _ p L j hC hB hM hhR hj.le (hg j))
  exact (add_le_add hcu hge).trans_eq (by rw [div_pow]; ring)

lemma canonical_large_weight_gevrey_one (P : PsiTheory) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ σ : ℝ, 0 < σ → σ < Real.log ρ → ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 < M ∧
      (∀ g L : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
        ∀ Y ∈ Icc (0 : ℝ) y₀, δ₀ ≤ ((d.length : ℝ) + M * L) / (complexity g d.length : ℝ) →
        |profile P g d Y - ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
          C * B ^ L * ((d.length : ℝ) + M * L) ^ L / (complexity g d.length : ℝ) ^ L * Real.exp (σ * d.sum)) ∧
      (∀ g p L : ℕ, 1 ≤ p → Stable g p → 1 ≤ complexity g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        δ₀ ≤ ((p : ℝ) + M * L) / (complexity g p : ℝ) →
        |cuspCorrection P g p Y - ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ) ^ j| +
        |genusCorrection P g p Y - ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ) ^ j| ≤
          C * B ^ L * ((p : ℝ) + M * L) ^ L / (complexity g p : ℝ) ^ L) := by
  obtain ⟨ρ, hρ, hcoef⟩ := canonical_real_gevrey_one_coefficients P
  obtain ⟨X, hX, hbound⟩ := WP.scalar_corrections_abs_uniform P
  refine ⟨ρ, hρ, ?_⟩
  intro σ hσ hgap δ₀ hδ₀
  obtain ⟨C₀, B₀, M, hC₀, hB₀, hM, hpcoef, hscoef⟩ := hcoef σ hσ hgap
  let B := 2 * max B₀ δ₀⁻¹
  let C := 2 * (1 + X + C₀)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, B, M, hC, hB, hM, ?_, ?_⟩
  · intro g L d hd hs hh Y hY hδ
    have hb := profile_large_weight_exponential_from_coefficients P σ C₀ B₀ M δ₀ hσ.le hC₀.le hB₀.le hM.le hδ₀ hpcoef
      g L d hd hs hh Y hY hδ
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 1 + C₀ ≤ C)
        (pow_nonneg hB.le _)) (by positivity)) (by positivity)) (Real.exp_pos _).le
  · intro g p L hp hs hh Y hY hδ
    have hb := scalar_large_weight_exponential_from_coefficients P C₀ B₀ M δ₀ X hC₀.le hB₀.le hM.le hδ₀ hX.le hbound hscoef
      g p L hp hs hh Y hY hδ
    apply hb.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 2 * (X + C₀) ≤ C) (pow_nonneg hB.le _))
      (by positivity)) (by positivity)

#print axioms canonical_real_gevrey_one_coefficients
#print axioms single_weight_truncation_term_bound
#print axioms finite_expansion_large_weight_exponential
#print axioms profile_large_weight_exponential_from_coefficients
#print axioms scalar_large_weight_exponential_from_coefficients
#print axioms canonical_large_weight_gevrey_one
end WP.HigherOrder.V5
