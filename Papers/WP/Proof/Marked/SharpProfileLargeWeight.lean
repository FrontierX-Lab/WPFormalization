import Papers.WP.Proof.HigherOrder.LargeWeightRemainder

/-! The large-weight regime of the sharp numerical profile estimate follows
from its sharp coefficients and the actual profile bound by one. -/

noncomputable section
namespace WP.HigherOrder
open Set Finset

/-- One marking power and two degree powers at each expansion order. -/
def sharpProfileOrderWeight (M : ℝ) (L : ℕ) (d : List ℕ) : ℝ :=
  ((d.length:ℝ)+M*L)*((d.sum:ℝ)+M*L)^2

lemma sharpProfileOrderWeight_nonneg {M : ℝ} (hM : 0 ≤ M) (L : ℕ) (d : List ℕ) :
    0 ≤ sharpProfileOrderWeight M L d := by
  unfold sharpProfileOrderWeight
  positivity

lemma sharpProfileOrderWeight_mono {M : ℝ} (hM : 0 ≤ M) (d : List ℕ) :
    Monotone (fun L => sharpProfileOrderWeight M L d) := by
  intro j L hj
  have hjL : (j:ℝ) ≤ (L:ℝ) := by exact_mod_cast hj
  have h := mul_le_mul_of_nonneg_left hjL hM
  unfold sharpProfileOrderWeight
  exact mul_le_mul (by linarith only [h]) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
    (sq_nonneg _) (by positivity)

/-- In the large-weight region the original profile and its canonical
truncation have the sharp mixed remainder once the coefficients do. -/
theorem actual_sharp_profile_large_weight (P : PsiTheory)
    (C B M δ : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hCoeff : ∀ j : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profileCoefficient P Y d j| ≤ C*B^j*sharpProfileOrderWeight M j d^j)
    (g L : ℕ) (d : List ℕ) (hd : 1 ≤ d.length) (hs : Stable g d.length)
    (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀)
    (hLarge : δ ≤ sharpProfileOrderWeight M L d/(complexity g d.length:ℝ)) :
    |profile P g d Y - ∑ j ∈ range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
      (1+C)*(2*max B δ⁻¹)^L*(sharpProfileOrderWeight M L d/(complexity g d.length:ℝ))^L := by
  let h : ℝ := complexity g d.length
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g d.length by unfold Stable complexity at *; omega)
  obtain ⟨hP0, hP1⟩ := normalized_profile_bounds P g d hs (by omega) Y hY
  have hp0 : 0 ≤ profile P g d Y := hP0
  have hp : |profile P g d Y| ≤ 1 := (abs_of_nonneg hp0).trans_le hP1
  let a (j : ℕ) := profileCoefficient P Y d j/h^j
  let R := sharpProfileOrderWeight M L d/h
  have hA (j : ℕ) (hj : j < L) : |a j| ≤ C*B^j*R^j := by
    unfold a R
    rw [abs_div, abs_of_pos (pow_pos hh _), div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hh.le _)
    exact (hCoeff j d hd Y hY).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sharpProfileOrderWeight_nonneg hM j d)
        (sharpProfileOrderWeight_mono hM d hj.le) _) (mul_nonneg hC (pow_nonneg hB _)))
  exact finite_expansion_large_weight_bound _ a L 1 C B δ R (by norm_num) hC hB hδ
    hLarge hp hA

end WP.HigherOrder
