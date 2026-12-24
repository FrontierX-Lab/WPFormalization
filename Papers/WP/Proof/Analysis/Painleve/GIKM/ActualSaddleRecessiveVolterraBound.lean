import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A quantitative weighted estimate for the ordered recessive-column equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Filter Set

private lemma integral_exp_tail {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-c * (s - t))) (Ioi t) ∧
      (∫ s : ℝ in Ioi t, Real.exp (-c * (s - t))) = c⁻¹ := by
  have hEx (s : ℝ) : Real.exp (-c * (s - t)) = Real.exp (c * t) * Real.exp (-c * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hEx]
  constructor
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) t).const_mul _
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc), neg_div_neg_eq, ← mul_div_assoc,
      ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_div]

private lemma integral_inv_square_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Ioi t) ∧
      (∫ s : ℝ in Ioi t, (s ^ 2)⁻¹) = t⁻¹ := by
  have h (s : ℝ) (hs : s ∈ Ioi t) : (s ^ 2)⁻¹ = s ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.rpow_neg (ht.trans hs).le]
    norm_cast
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ht).congr_fun
      (fun s hs => (h s hs).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by norm_num) ht]
    norm_num [Real.rpow_neg_one]

private lemma integral_inv_sixth_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (s ^ 6)⁻¹) (Ioi t) ∧
      (∫ s : ℝ in Ioi t, (s ^ 6)⁻¹) = (5 * t ^ 5)⁻¹ := by
  have h (s : ℝ) (hs : s ∈ Ioi t) : (s ^ 6)⁻¹ = s ^ (-6 : ℝ) := by
    rw [show (-6 : ℝ) = -(6 : ℝ) from rfl, Real.rpow_neg (ht.trans hs).le]
    norm_cast
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ht).congr_fun
      (fun s hs => (h s hs).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by norm_num) ht]
    norm_num
    ring

/-- Weighted integration bounds the neutral and decaying components of the original normalization. -/
theorem recessiveVolterra_uniform_bound {u v r₁₁ r₁₂ r₂₁ r₂₂ : ℝ → ℂ}
    {E : ℝ → ℝ → ℂ} {K D β : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hβ : 0 < β)
    (hSmall : D + K * (K + D) / (5 * β) ≤ 1 / 2) (hSmall' : (K + D) / β ≤ 1 / 2)
    (hBdd : BddAbove ((fun t => max ‖u t‖ ‖v t‖) '' Ici (1 : ℝ)))
    (hDiag : ∀ t : ℝ, 1 ≤ t → ‖r₁₁ t‖ ≤ D / t ^ 2 ∧ ‖r₂₂ t‖ ≤ D / t ^ 2)
    (hOff : ∀ t : ℝ, 1 ≤ t → ‖r₁₂ t‖ ≤ K / t ∧ ‖r₂₁ t‖ ≤ K / t)
    (hE : ∀ t s : ℝ, 1 ≤ t → t < s → ‖E t s‖ ≤ Real.exp (-(β * t ^ 4) * (s - t)))
    (hU : ∀ t : ℝ, 1 ≤ t →
      u t = 1 - ∫ s : ℝ in Ioi t, r₁₁ s * u s + r₁₂ s * v s)
    (hV : ∀ t : ℝ, 1 ≤ t →
      v t = -(∫ s : ℝ in Ioi t, E t s * (r₂₁ s * u s + r₂₂ s * v s))) :
    ∀ t : ℝ, 1 ≤ t → ‖u t‖ ≤ 2 ∧ ‖v t‖ ≤ (2 * (K + D)) / (β * t ^ 5) := by
  let B := (fun t => max ‖u t‖ ‖v t‖) '' Ici (1 : ℝ)
  let M := sSup B
  have hM (t : ℝ) (ht : 1 ≤ t) : max ‖u t‖ ‖v t‖ ≤ M := le_csSup hBdd ⟨t, ht, rfl⟩
  have hM₀ : 0 ≤ M := ((norm_nonneg (u 1)).trans (le_max_left _ _)).trans (hM 1 le_rfl)
  have hV' (t : ℝ) (ht : 1 ≤ t) : ‖v t‖ ≤ ((K + D) * M) / (β * t ^ 5) := by
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    have hC : 0 < β * t ^ 4 := by positivity
    let A := (K + D) * M / t
    have hInt := integral_exp_tail hC t
    have hDom (s : ℝ) (hs : s ∈ Ioi t) :
        ‖E t s * (r₂₁ s * u s + r₂₂ s * v s)‖ ≤ A * Real.exp (-(β * t ^ 4) * (s - t)) := by
      have htS : t ≤ s := hs.le
      have hS := ht.trans htS
      have hs₀ := ht₀.trans hs
      have hDss : D / s ^ 2 ≤ D / t :=
        div_le_div_of_nonneg_left hD ht₀ (htS.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hS) hs₀.le]))
      have hKss : K / s ≤ K / t := div_le_div_of_nonneg_left hK ht₀ htS
      have hMass : ‖r₂₁ s * u s + r₂₂ s * v s‖ ≤ A := calc
        _ ≤ ‖r₂₁ s‖ * ‖u s‖ + ‖r₂₂ s‖ * ‖v s‖ := by simpa only [norm_mul] using norm_add_le (r₂₁ s * u s) (r₂₂ s * v s)
        _ ≤ (K / t) * M + (D / t) * M := by
          have hMs := hM s hS
          exact add_le_add
            (mul_le_mul (((hOff s hS).2).trans hKss) ((le_max_left _ _).trans hMs) (norm_nonneg _) (by positivity))
            (mul_le_mul (((hDiag s hS).2).trans hDss) ((le_max_right _ _).trans hMs) (norm_nonneg _) (by positivity))
        _ = A := by dsimp [A]; ring
      rw [norm_mul, mul_comm A]
      exact mul_le_mul (hE t s ht hs) hMass (norm_nonneg _) (Real.exp_pos _).le
    have hh := MeasureTheory.norm_integral_le_of_norm_le (hInt.1.const_mul A)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hDom))
    rw [hV t ht, norm_neg]
    refine hh.trans_eq ?_
    rw [integral_const_mul, hInt.2]
    dsimp only [A]
    field_simp [ht₀.ne', hβ.ne']
  have hU' (t : ℝ) (ht : 1 ≤ t) : ‖u t‖ ≤ 1 + (1 / 2 : ℝ) * M := by
    let L := K * ((K + D) * M) / β
    have hInt₂ := integral_inv_square_tail (zero_lt_one.trans_le ht)
    have hInt₆ := integral_inv_sixth_tail (zero_lt_one.trans_le ht)
    have hDom (s : ℝ) (hs : s ∈ Ioi t) :
        ‖r₁₁ s * u s + r₁₂ s * v s‖ ≤ D * M * (s ^ 2)⁻¹ + L * (s ^ 6)⁻¹ := by
      have hs₁ : 1 ≤ s := ht.trans hs.le
      have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
      have hUs : ‖u s‖ ≤ M := (le_max_left _ _).trans (hM s hs₁)
      calc
        _ ≤ ‖r₁₁ s‖ * ‖u s‖ + ‖r₁₂ s‖ * ‖v s‖ := by simpa only [norm_mul] using norm_add_le (r₁₁ s * u s) (r₁₂ s * v s)
        _ ≤ (D / s ^ 2) * M + (K / s) * (((K + D) * M) / (β * s ^ 5)) := by
          exact add_le_add (mul_le_mul (hDiag s hs₁).1 hUs (norm_nonneg _) (by positivity))
            (mul_le_mul (hOff s hs₁).1 (hV' s hs₁) (norm_nonneg _) (by positivity))
        _ = _ := by dsimp only [L]; field_simp [hβ.ne', hs₀.ne']
    have hInt := (hInt₂.1.const_mul (D * M)).add (hInt₆.1.const_mul L)
    have hh := MeasureTheory.norm_integral_le_of_norm_le hInt
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hDom))
    have hInv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hInv₅ : (5 * t ^ 5)⁻¹ ≤ (5 : ℝ)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 5)).mpr
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ht))
    change ‖∫ s : ℝ in Ioi t, r₁₁ s * u s + r₁₂ s * v s‖ ≤
      ∫ s : ℝ in Ioi t, D * M * (s ^ 2)⁻¹ + L * (s ^ 6)⁻¹ at hh
    rw [integral_add (hInt₂.1.const_mul (D * M)) (hInt₆.1.const_mul L), integral_const_mul,
      integral_const_mul, hInt₂.2, hInt₆.2] at hh
    rw [hU t ht]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    apply add_le_add (le_refl (1 : ℝ))
    refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hInv (by positivity))
      (mul_le_mul_of_nonneg_left hInv₅ (by dsimp [L]; positivity))).trans ?_)
    rw [mul_one, show D * M + L * (5 : ℝ)⁻¹ = (D + K * (K + D) / (5 * β)) * M by dsimp [L]; ring]
    exact mul_le_mul_of_nonneg_right hSmall hM₀
  have hMle : M ≤ 1 + (1 / 2 : ℝ) * M := by
    have hNonempty : B.Nonempty := ⟨_, 1, mem_Ici.mpr (le_refl (1 : ℝ)), rfl⟩
    apply csSup_le hNonempty
    rintro y ⟨t, ht, rfl⟩
    apply max_le (hU' t ht)
    have hMajor : ((K + D) * M) / (β * t ^ 5) ≤ ((K + D) / β) * M := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hβ (le_mul_of_one_le_right hβ.le (one_le_pow₀ ht))
    exact (hV' t ht).trans (hMajor.trans ((mul_le_mul_of_nonneg_right hSmall' hM₀).trans (by linarith)))
  have hM₂ : M ≤ 2 := by linarith
  intro t ht
  refine ⟨((le_max_left _ _).trans (hM t ht)).trans hM₂, (hV' t ht).trans ?_⟩
  have hBound := mul_le_mul_of_nonneg_left hM₂ (add_nonneg hK hD)
  rw [mul_comm (2 : ℝ)]
  exact div_le_div_of_nonneg_right hBound (mul_nonneg hβ.le (pow_nonneg (zero_le_one.trans ht) _))

end WP.Analysis.PainleveKapaevSaddleActual
