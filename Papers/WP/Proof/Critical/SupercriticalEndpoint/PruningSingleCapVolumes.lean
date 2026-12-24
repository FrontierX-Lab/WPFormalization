import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant

/-! The one-cap allocation bound in the proof of (Q.7). The old boundary
stays on the side with a cusps. The other side has l cusps and one new cuff. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.PruningAttachment
open WP WP.Analysis WP.External WP.RandomGeometry WP.V5.DenseCapCount
open WP.V5.CoefficientsVolume.Continuation

private theorem planar_cap_allocation_eq_weights (P : PsiTheory) (a l : ℕ)
    (ha : 1 ≤ a) (hl : 2 ≤ l) :
    (Nat.choose (a+l) a : ℝ) * volumeModel P 0 (a+2) * volumeModel P 0 (l+1) /
      volumeModel P 0 (a+l+1) =
      xCritical / (2 * Real.pi ^ 2) / 2 * ((a : ℝ)+1) *
        (generalPlanarTypeWeight P (a+1) xCritical *
          generalPlanarTypeWeight P l xCritical /
          generalPlanarTypeWeight P (a+l) xCritical) := by
  let q := xCritical / (2 * Real.pi ^ 2)
  have hq : 0 < q := div_pos critical_x_pos (by positivity)
  have hV : 0 < volumeModel P 0 (a+l+1) :=
    diagonal_volume_pos_nonempty P 0 _ (by omega) (by unfold Stable; omega)
  have hChoose : (Nat.choose (a+l) a : ℝ) * (a.factorial : ℝ) * (l.factorial : ℝ) =
      ((a+l).factorial : ℝ) := by
    exact_mod_cast
      (by simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (n := a+l) (k := a) (by omega))
  have hF (k : ℕ) : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hPow : q ^ (a+l-2) = q ^ ((a+1)-2) * q ^ (l-2) * q := by
    rw [show a+l-2 = ((a+1)-2)+(l-2)+1 by omega, pow_succ, pow_add]
  have hFA : ((a+1).factorial : ℝ) = ((a : ℝ)+1) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [general_planar_type_weight_formula P (a+1) (by omega),
    general_planar_type_weight_formula P l hl,
    general_planar_type_weight_formula P (a+l) (by omega)]
  change (Nat.choose (a+l) a : ℝ) * volumeModel P 0 (a+2) * volumeModel P 0 (l+1) /
      volumeModel P 0 (a+l+1) =
      q / 2 * ((a : ℝ)+1) *
        ((2*volumeModel P 0 (a+2)/((a+1).factorial : ℝ)*q^((a+1)-2)) *
          (2*volumeModel P 0 (l+1)/(l.factorial : ℝ)*q^(l-2)) /
          (2*volumeModel P 0 (a+l+1)/((a+l).factorial : ℝ)*q^(a+l-2)))
  rw [hPow, hFA, ← hChoose]
  field_simp [hq.ne', hV.ne', (hF a).ne', (hF l).ne',
    show (a : ℝ)+1 ≠ 0 by positivity,
    show (Nat.choose (a+l) a : ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos (by omega : a ≤ a+l)).ne']

/-- The original genus-zero allocation ratio used for the uniform
single-cap attachment expectation. The old boundary is distinguished,
so the labelled cusp allocation factor is exactly `choose (a+l) a`. -/
theorem planar_cap_allocation_ratio_le (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ a l : ℕ, 1 ≤ a → 2 ≤ l →
      (Nat.choose (a+l) a : ℝ) * volumeModel P 0 (a+2) * volumeModel P 0 (l+1) /
        volumeModel P 0 (a+l+1) ≤
          C * (((a+l : ℕ) : ℝ) ^ (5/2 : ℝ) /
            ((a : ℝ) ^ (3/2 : ℝ) * (l : ℝ) ^ (5/2 : ℝ))) := by
  obtain ⟨c,C,hc,hC,hW⟩ := critical_cap_weight_power_bounds P
  let q := xCritical / (2 * Real.pi ^ 2)
  have hq : 0 < q := div_pos critical_x_pos (by positivity)
  let B := q/2 * (2*C) * (C * (2:ℝ)^(5/2:ℝ)) * c⁻¹
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro a l ha hl
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < (l : ℝ) := by linarith
  let k := a+l
  have hk₀ : 0 < (k : ℝ) := by dsimp [k]; positivity
  let w (j : ℕ) := generalPlanarTypeWeight P j xCritical
  have hw (j : ℕ) (hj : 2 ≤ j) :
      c * ((j : ℝ)-1)^(-5/2:ℝ) ≤ w j ∧ w j ≤ C * ((j : ℝ)-1)^(-5/2:ℝ) := by
    have he : (((j-2 : ℕ) : ℝ)+1) = (j : ℝ)-1 := by
      rw [Nat.cast_sub hj]; norm_num; ring
    simpa only [w, show j-2+2=j by omega, he] using hW (j-2)
  have hw₀ (j : ℕ) : 0 ≤ w j :=
    general_planar_type_weight_nonneg P j xCritical critical_x_pos.le
  have hwa : w (a+1) ≤ C * (a : ℝ)^(-5/2:ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using (hw (a+1) (by omega)).2
  have hA : ((a : ℝ)+1) * w (a+1) ≤ 2*C * (a : ℝ)^(-3/2:ℝ) := by
    calc
      _ ≤ (2*(a : ℝ))*(C*(a : ℝ)^(-5/2:ℝ)) :=
        mul_le_mul (by linarith) hwa (hw₀ _) (by positivity)
      _ = (2*C)*((a : ℝ)*(a : ℝ)^(-5/2:ℝ)) := by ring
      _ = _ := by
        have he : (a : ℝ)*(a : ℝ)^(-5/2:ℝ) = (a : ℝ)^(-3/2:ℝ) := by
          calc
            _ = (a : ℝ)^(1:ℝ)*(a : ℝ)^(-5/2:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add ha₀]; norm_num
        rw [he]
  have hL : w l ≤ (C * (2:ℝ)^(5/2:ℝ)) * (l : ℝ)^(-5/2:ℝ) := by
    calc
      _ ≤ C * ((l : ℝ)-1)^(-5/2:ℝ) := (hw l hl).2
      _ ≤ C * ((l : ℝ)/2)^(-5/2:ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) hC.le
      _ = _ := by
        rw [Real.div_rpow hl₀.le (by norm_num : (0:ℝ) ≤ 2),
          show (-5/2:ℝ) = -(5/2) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
        ring
  have hK : c * (k : ℝ)^(-5/2:ℝ) ≤ w k :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by dsimp [k]; push_cast; linarith)
        (by linarith) (by norm_num)) hc.le).trans (hw k (by dsimp [k]; omega)).1
  have hkW : 0 < w k := (by positivity : 0 < c * (k : ℝ)^(-5/2:ℝ)).trans_le hK
  have hI : (w k)⁻¹ ≤ c⁻¹ * (k : ℝ)^(5/2:ℝ) := by
    have hh := (inv_le_inv₀ hkW (show 0 < c * (k : ℝ)^(-5/2:ℝ) by positivity)).2 hK
    rw [show (-5/2:ℝ) = -(5/2) by ring] at hh
    simpa only [mul_inv, Real.rpow_neg hk₀.le, inv_inv] using hh
  rw [planar_cap_allocation_eq_weights P a l ha hl]
  change q/2 * ((a : ℝ)+1) * (w (a+1) * w l / w k) ≤ _
  calc
    _ = q/2 * (((a : ℝ)+1)*w (a+1)) * w l * (w k)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ q/2 * (2*C*(a : ℝ)^(-3/2:ℝ)) *
        ((C * (2:ℝ)^(5/2:ℝ)) * (l : ℝ)^(-5/2:ℝ)) * (c⁻¹*(k : ℝ)^(5/2:ℝ)) := by
      apply mul_le_mul _ hI (inv_nonneg.mpr (hw₀ k)) (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hL (hw₀ l) (by positivity)
    _ = _ := by
      rw [show (-3/2:ℝ) = -(3/2) by ring, show (-5/2:ℝ) = -(5/2) by ring,
        Real.rpow_neg ha₀.le, Real.rpow_neg hl₀.le]
      dsimp only [B, k]
      simp only [div_eq_mul_inv, mul_inv]
      ring

universe u v

/-- The labelled one-boundary WP allocation density before its new twist
    factor. The inherited cuff is assigned only to the rooted side. -/
def planarCapWPAllocationRatio {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (a l : ℕ) (L t : ℝ) : ℝ :=
  let root := activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]
  let child := activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ => t)
  let parent := activeBoundaryLengths (show 1 ≤ a+l+1 by omega) (fun _ => L)
  (Nat.choose (a+l) a : ℝ) *
    wpVolume G 0 (a+2) root * wpVolume G 0 (l+1) child / wpVolume G 0 (a+l+1) parent

/-- The same allocation bound for the actual positive old boundary and
    new cut, before the one-curve twist integral. All boundary lengths
    remain physical and both small lengths may vary independently. -/
theorem planar_cap_positive_boundary_allocation_ratio_le (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a l : ℕ), 1 ≤ a → 2 ≤ l → ∀ (L t : ℝ),
      L ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      planarCapWPAllocationRatio G a l L t ≤
        C * (((a+l : ℕ) : ℝ) ^ (5/2 : ℝ) /
          ((a : ℝ) ^ (3/2 : ℝ) * (l : ℝ) ^ (5/2 : ℝ))) := by
  obtain ⟨C,hC,halloc⟩ := planar_cap_allocation_ratio_le P
  refine ⟨Real.exp 1 ^ 2 * C, by positivity, ?_⟩
  intro a l ha hl L t hL ht
  let root := activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]
  let child := activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ => t)
  let parent := activeBoundaryLengths (show 1 ≤ a+l+1 by omega) (fun _ => L)
  have hRoot (i : Fin (a+2)) : 0 ≤ root i := by
    refine activeBoundaryLengths_nonneg (show 2 ≤ a+2 by omega) ![L,t] ?_ i
    intro j
    fin_cases j
    · exact hL.1
    · exact ht.1
  have hChild (i : Fin (l+1)) : 0 ≤ child i :=
    activeBoundaryLengths_nonneg (show 1 ≤ l+1 by omega) (fun _ => t) (fun _ => ht.1) i
  have hParent (i : Fin (a+l+1)) : 0 ≤ parent i :=
    activeBoundaryLengths_nonneg (show 1 ≤ a+l+1 by omega) (fun _ => L) (fun _ => hL.1) i
  have hsA : Stable 0 (a+2) := by unfold Stable; omega
  have hsL : Stable 0 (l+1) := by unfold Stable; omega
  have hsK : Stable 0 (a+l+1) := by unfold Stable; omega
  have hAV : 0 < cuspVolume G 0 (a+2) :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (a+2) hsA (by omega)
  have hLV : 0 < cuspVolume G 0 (l+1) :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (l+1) hsL (by omega)
  have hKV : 0 < cuspVolume G 0 (a+l+1) :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (a+l+1) hsK (by omega)
  have hroot := (geometric_boundary_majorant_nonempty P G 0 (a+2) hsA (by omega) root hRoot).2.2
  have hchild := (geometric_boundary_majorant_nonempty P G 0 (l+1) hsL (by omega) child hChild).2.2
  have hparent := (geometric_boundary_majorant_nonempty P G 0 (a+l+1)
    hsK (by omega) parent hParent).1
  have ha₀ : 0 ≤ wpVolume G 0 (a+2) root := ENNReal.toReal_nonneg
  have hl₀ : 0 ≤ wpVolume G 0 (l+1) child := ENNReal.toReal_nonneg
  have hARoot : wpVolume G 0 (a+2) root ≤ Real.exp 1 * cuspVolume G 0 (a+2) := by
    apply ((div_le_iff₀ hAV).mp hroot).trans
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hAV.le
    dsimp only [root]
    rw [activeBoundaryLengths_sum, Fin.sum_univ_two]
    change (L+t)/2 ≤ 1
    linarith only [hL.2, ht.2]
  have hLChild : wpVolume G 0 (l+1) child ≤ Real.exp 1 * cuspVolume G 0 (l+1) := by
    apply ((div_le_iff₀ hLV).mp hchild).trans
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hLV.le
    dsimp only [child]
    rw [activeBoundaryLengths_sum, Fin.sum_univ_one]
    linarith only [ht.2]
  have hKParent : cuspVolume G 0 (a+l+1) ≤ wpVolume G 0 (a+l+1) parent := by
    simpa only [one_mul] using (le_div_iff₀ hKV).mp hparent
  dsimp only [planarCapWPAllocationRatio]
  calc
    _ ≤ (Nat.choose (a+l) a : ℝ) *
        ((Real.exp 1 * cuspVolume G 0 (a+2)) * (Real.exp 1 * cuspVolume G 0 (l+1))) /
          cuspVolume G 0 (a+l+1) := by
      rw [mul_assoc]
      refine div_le_div₀ ?_ ?_ hKV hKParent
      · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (by positivity))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hARoot hLChild hl₀ (by positivity))
          (Nat.cast_nonneg _)
    _ = Real.exp 1 ^ 2 * ((Nat.choose (a+l) a : ℝ) *
        volumeModel P 0 (a+2) * volumeModel P 0 (l+1) / volumeModel P 0 (a+l+1)) := by
      rw [Geometry.cuspVolume_eq_volumeModel P G 0 (a+2) hsA,
        Geometry.cuspVolume_eq_volumeModel P G 0 (l+1) hsL,
        Geometry.cuspVolume_eq_volumeModel P G 0 (a+l+1) hsK]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (halloc a l ha hl) (sq_nonneg (Real.exp 1))).trans_eq (by ring)

private theorem sqrt_le_two_sqrt {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 4*y) :
    Real.sqrt x ≤ 2 * Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hy]
  norm_num
  exact h

private theorem cap_harmonic_term_le (a l : ℝ) (ha : 1 ≤ a) (hl : 1 ≤ l) :
    Real.sqrt (a+l) / (a^(3/2:ℝ) * Real.sqrt l) ≤
      2*a^(-3/2:ℝ) + 4/(a+l) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hra : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha₀
  have hrl : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl₀
  have hk : 0 < a+l := add_pos ha₀ hl₀
  by_cases h : a ≤ l
  · have hroot : Real.sqrt (a+l) ≤ 2 * Real.sqrt l :=
      sqrt_le_two_sqrt hl₀.le (by linarith)
    have hf : Real.sqrt (a+l) / Real.sqrt l ≤ 2 := (div_le_iff₀ hrl).mpr hroot
    calc
      _ = (Real.sqrt (a+l) / Real.sqrt l) * (a^(3/2:ℝ))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 2*(a^(3/2:ℝ))⁻¹ := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = 2*a^(-3/2:ℝ) := by
        rw [show (-3/2:ℝ) = -(3/2) by ring, Real.rpow_neg ha₀.le]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hroot : Real.sqrt (a+l) ≤ 2 * Real.sqrt a :=
      sqrt_le_two_sqrt ha₀.le (by linarith [lt_of_not_ge h])
    have hf : Real.sqrt (a+l) / Real.sqrt a ≤ 2 := (div_le_iff₀ hra).mpr hroot
    have hpow : a^(3/2:ℝ) = a*Real.sqrt a := by
      rw [show (3/2:ℝ) = 1+1/2 by ring, Real.rpow_add ha₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hrl₁ : 1 ≤ Real.sqrt l := by simpa using Real.sqrt_le_sqrt hl
    calc
      _ = (Real.sqrt (a+l) / Real.sqrt a) / (a*Real.sqrt l) := by
        rw [hpow]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ 2/(a*Real.sqrt l) := div_le_div_of_nonneg_right hf (by positivity)
      _ ≤ 2/a := div_le_div_of_nonneg_left (by norm_num) ha₀
        (le_mul_of_one_le_right ha₀.le hrl₁)
      _ ≤ 4/(a+l) := (div_le_div_iff₀ ha₀ hk).mpr (by linarith [lt_of_not_ge h])
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The original endpoint-weight sum stays uniformly bounded, including
    the empty allocation interval when the cap has two cusps. -/
theorem cap_attachment_harmonic_sum_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∑ a ∈ Finset.Icc 1 (k-2),
        Real.sqrt (k : ℝ) / ((a : ℝ)^(3/2:ℝ) * Real.sqrt ((k-a : ℕ) : ℝ))) ≤ C := by
  let f (a : ℕ) := (a : ℝ)^(-3/2:ℝ)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hf₀ (a : ℕ) : 0 ≤ f a := Real.rpow_nonneg (by positivity) _
  let C := 2 * (∑' a : ℕ, f a) + 4
  have hSum : 0 ≤ ∑' a : ℕ, f a := tsum_nonneg hf₀
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro k hk
  let I := Finset.Icc 1 (k-2)
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hCard : (I.card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show I.card ≤ k by dsimp [I]; rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ a ∈ I, (2 * f a + 4/(k : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
      have hlR : (1 : ℝ) ≤ ((k-a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k-a by omega)
      have hsum : (a : ℝ) + ((k-a : ℕ) : ℝ) = k := by exact_mod_cast (show a+(k-a)=k by omega)
      simpa only [hsum, f] using cap_harmonic_term_le _ _ haR hlR
    _ = 2 * (∑ a ∈ I, f a) + (I.card : ℝ) * (4/(k : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum I (fun a _ => hf₀ a)) (by norm_num)
      · exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by field_simp [hk₀.ne'])

private theorem area_ratio_weight_le_harmonic (a l : ℝ) (ha : 1 ≤ a) (hl : 2 ≤ l) :
    (2*(l-1)/(a+l-1))^2 * ((a+l)^(5/2:ℝ) / (a^(3/2:ℝ)*l^(5/2:ℝ))) ≤
      4*(Real.sqrt (a+l)/(a^(3/2:ℝ)*Real.sqrt l)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hl₀ : 0 < l := by linarith
  have hk : 0 < a+l := add_pos ha₀ hl₀
  have hd : 0 < a+l-1 := by linarith
  have hratio : 2*(l-1)/(a+l-1) ≤ 2*l/(a+l) :=
    (div_le_div_iff₀ hd hk).mpr (by nlinarith)
  have hsquare := pow_le_pow_left₀ (div_nonneg (by linarith) hd.le) hratio 2
  have hpow (x : ℝ) (hx : 0 < x) : x^(5/2:ℝ) = x^2 * Real.sqrt x := by
    rw [show (5/2:ℝ) = 2+1/2 by ring, Real.rpow_add hx,
      ← Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2]
    norm_num
  calc
    _ ≤ (2*l/(a+l))^2 * ((a+l)^(5/2:ℝ)/(a^(3/2:ℝ)*l^(5/2:ℝ))) :=
      mul_le_mul_of_nonneg_right hsquare (by positivity)
    _ = _ := by
      rw [hpow l hl₀, hpow (a+l) hk]
      field_simp [hl₀.ne', hk.ne', (Real.sqrt_pos.mpr hl₀).ne',
        (Real.rpow_pos_of_pos ha₀ (3/2:ℝ)).ne']
      ring

open Set MeasureTheory
open scoped ENNReal

/-- The finite original WP volume integral in the proof of the one-cap
    attachment bound. The physical twist cancels π/t and the larger area
    ratio used here also covers the trimmed-mass estimate. -/
theorem planar_cap_attachment_volume_integral_le (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (L δ : ℝ),
      L ∈ Icc 0 δ → δ ≤ 1 →
      (∑ a ∈ Finset.Icc 1 (k-2),
        ∫⁻ t in Ioc (0:ℝ) δ, ENNReal.ofReal
          ((2 * (((k-a : ℕ) : ℝ)-1) / ((k : ℝ)-1))^2 * (Real.pi/t) *
            planarCapWPAllocationRatio G a (k-a) L t * t)) ≤ ENNReal.ofReal (C*δ) := by
  obtain ⟨C,hC,halloc⟩ := planar_cap_positive_boundary_allocation_ratio_le P G
  obtain ⟨B,hB,hSum⟩ := cap_attachment_harmonic_sum_bounded
  refine ⟨4*Real.pi*C*B, by positivity, ?_⟩
  intro k hk L δ hL hδ
  let I := Finset.Icc 1 (k-2)
  let U (a : ℕ) := Real.sqrt (k : ℝ) / ((a : ℝ)^(3/2:ℝ) * Real.sqrt ((k-a : ℕ) : ℝ))
  have hU (a : ℕ) : 0 ≤ U a := by dsimp [U]; positivity
  have hδ₀ : 0 ≤ δ := hL.1.trans hL.2
  have hTerm (a : ℕ) (ha : a ∈ I) :
      (∫⁻ t in Ioc (0:ℝ) δ, ENNReal.ofReal
        ((2 * (((k-a : ℕ) : ℝ)-1) / ((k : ℝ)-1))^2 * (Real.pi/t) *
          planarCapWPAllocationRatio G a (k-a) L t * t)) ≤
        ENNReal.ofReal ((4*Real.pi*C*U a)*δ) := by
    let l := k-a
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    have hl : 2 ≤ l := by dsimp [l]; omega
    have he : a+l = k := by dsimp [l]; omega
    have heR : (a : ℝ) + (l : ℝ) = k := by exact_mod_cast he
    have hA : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hL' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    let w := (2 * ((l : ℝ)-1) / ((k : ℝ)-1)) ^ 2
    let S := ((k : ℝ)^(5/2:ℝ)) / ((a : ℝ)^(3/2:ℝ) * (l : ℝ)^(5/2:ℝ))
    have hw : w * S ≤ 4 * U a := by
      simpa only [heR, w, S, U, l] using area_ratio_weight_le_harmonic (a:ℝ) (l:ℝ) hA hL'
    calc
      _ ≤ ∫⁻ _ in Ioc (0:ℝ) δ, ENNReal.ofReal (4*Real.pi*C*U a) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        apply ENNReal.ofReal_le_ofReal
        have h := halloc a l ha₁ hl L t ⟨hL.1,hL.2.trans hδ⟩ ⟨ht.1.le,ht.2.trans hδ⟩
        rw [he] at h
        change w * (Real.pi/t) * planarCapWPAllocationRatio G a l L t * t ≤ _
        calc
          _ = Real.pi * w * planarCapWPAllocationRatio G a l L t := by
            field_simp [ht.1.ne']
          _ ≤ Real.pi * w * (C * S) := mul_le_mul_of_nonneg_left h (by dsimp [w]; positivity)
          _ = Real.pi*C*(w*S) := by ring
          _ ≤ Real.pi*C*(4*U a) := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = _ := by ring
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Real.pi*C*U a)]
  calc
    _ ≤ ∑ a ∈ I, ENNReal.ofReal ((4*Real.pi*C*U a)*δ) := Finset.sum_le_sum hTerm
    _ = ENNReal.ofReal (4*Real.pi*C * (∑ a ∈ I, U a) * δ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSum k hk) (by positivity)) hδ₀)

end WP.V5.Stage1.PruningAttachment
