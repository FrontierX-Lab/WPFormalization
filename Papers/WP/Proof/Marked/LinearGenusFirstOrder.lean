import Papers.WP.Proof.Marked.LinearScalarFirstOrder

/-! Actual KdV (including the independent p=1 input) and the complete
linear-window first-order conclusion, with the original scalar definitions. -/
noncomputable section
namespace WP
open Set
theorem genus_linear_markings_first_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ g p : ℕ,
      1 ≤ p → Stable g p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
        |genusCorrection P g p Y - 1| ≤ C * ((p : ℝ) + 1) / (complexity g p : ℝ) := by
  obtain ⟨ηp, Cp, hηp, hηp1, hCp, hprofile⟩ := profile_linear_markings_first_order P
  obtain ⟨ηt, Ct, hηt, hηtq, hCt, hsep⟩ := separating_linear_markings_bounds P
  obtain ⟨Co, hCo, Go, hO⟩ := marked_genus_all_proof P 1
  let η := min (min ηp ηt) (min (1 / 4) (1 / (4 * ((Go + 2 : ℕ) : ℝ))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηp' : η ≤ ηp := (min_le_left _ _).trans (min_le_left _ _)
  have hηt' : η ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hηq : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηG : η * (4 * ((Go + 2 : ℕ) : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 4 * ((Go + 2 : ℕ) : ℝ))).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  let C : ℝ := 2 * Cp + 2 * Ct + 2 * Co + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η, C, hη, by linarith, hC, ?_⟩
  intro g p hp hs hpη Y hY
  have hh : (0 : ℝ) < complexity g p := by
    exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *; omega)
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq hh.le
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by unfold Stable at hs; omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hg2 : 2 ≤ g := by
    by_contra hg
    have he : (complexity g p : ℝ) ≤ p := by
      exact_mod_cast (show complexity g p ≤ p by unfold complexity; omega)
    have he' := mul_le_mul_of_nonneg_right hηq hh.le
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith only [he, he', hpη, hpR]
  have hg : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hpp := hpη.trans (mul_le_mul_of_nonneg_right hηp' hh.le)
  have hpt := hpη.trans (mul_le_mul_of_nonneg_right hηt' hh.le)
  by_cases hp1 : p=1
  · rcases hp1 with rfl
    have hH : 4 * ((Go + 2 : ℕ) : ℝ) ≤ complexity g 1 := by
      norm_num only [Nat.cast_one] at hpη
      have he := mul_le_mul_of_nonneg_right hpη
        (show 0 ≤ 4 * ((Go + 2 : ℕ) : ℝ) by positivity)
      have he' := mul_le_mul_of_nonneg_right hηG hh.le
      nlinarith only [he, he']
    have hgGo : Go ≤ g := by
      have he : 4 * (Go + 2) ≤ complexity g 1 := by exact_mod_cast hH
      unfold complexity at he
      omega
    have he := hO g hgGo Y hY
    have he' : |genusCorrection P g 1 Y-1| ≤ Co/(g:ℝ) := by
      rw [genusCorrection_of_pos P g 1 Y (by omega)]
      exact he
    apply he'.trans
    simp only [Nat.cast_one]
    apply (div_le_div_iff₀ hg hh).mpr
    have hf := mul_le_mul_of_nonneg_left hcomp hCo.le
    have hCcoef : 4*Co ≤ 2*C := by dsimp [C];linarith
    have hj := mul_le_mul_of_nonneg_right hCcoef hg.le
    nlinarith only [hf,hj]
  · have hp2 : 2 ≤ p := by omega
    let d : List ℕ := 1::List.replicate (p-1) 0
    have hd : d.length=p := by dsimp [d];simp;omega
    have hq := hprofile g p hp hs hpp Y hY d hd
    have hb := hq.2.trans (min_le_right 1 _)
    simp only [d,List.sum_cons,List.sum_replicate,nsmul_zero,add_zero,Nat.cast_one,mul_one] at hb
    have ht := (hsep g p hp hs hpt Y hY).2 hp2
    have ht0 : 0 ≤ separatingT P g p Y := by
      rw [separatingT_eq_markedSplitConvolution P g p hp2 Y]
      exact markedSplitConvolution_nonneg P g p 2 hg2 hp2 (Or.inr rfl) Y hY
    have hk := normalized_kdv_profile P g p (by omega) hp2 Y hY
    have hid : genusCorrection P g p Y-1=(profile P g d Y-1)-(3/2:ℝ)*separatingT P g p Y := by
      rw [genusCorrection_of_pos P g p Y (by omega)]
      change profile P g d Y=_ at hk
      linarith only [hk]
    rw [hid]
    have herr : |profile P g d Y-1|=1-profile P g d Y := by rw [abs_sub_comm,abs_of_nonneg hq.1]
    calc
      _ ≤ |profile P g d Y-1|+|(3/2:ℝ)*separatingT P g p Y| := abs_sub _ _
      _ = (1-profile P g d Y)+(3/2:ℝ)*separatingT P g p Y := by rw [herr,abs_mul,abs_of_nonneg (by
          norm_num : (0:ℝ) ≤ 3/2),abs_of_nonneg ht0]
      _ ≤ Cp*(1+(p:ℝ)+1)/(complexity g p:ℝ)+(3/2:ℝ)*(Ct*((p:ℝ)+1)/(complexity g p:ℝ)) :=
        add_le_add hb (mul_le_mul_of_nonneg_left ht (by norm_num))
      _ = (Cp*(1+(p:ℝ)+1)+(3/2:ℝ)*Ct*((p:ℝ)+1))/(complexity g p:ℝ) := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hh.le
        have hpc : 1+(p:ℝ)+1 ≤ 2*((p:ℝ)+1) := by nlinarith only [Nat.cast_nonneg (α:=ℝ) p]
        have he1 := mul_le_mul_of_nonneg_left hpc hCp.le
        have he2 : 2*Cp+(3/2:ℝ)*Ct ≤ C := by dsimp [C];linarith
        have he3 := mul_le_mul_of_nonneg_right he2 (show (0:ℝ) ≤ (p:ℝ)+1 by positivity)
        nlinarith only [he1,he3]

theorem linear_marking_first_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ g p : ℕ,
      1 ≤ p → Stable g p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
        (∀ d : List ℕ, d.length = p → 0 ≤ 1 - profile P g d Y ∧
          1 - profile P g d Y ≤ min 1
            (C * (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ))) ∧
        |cuspCorrection P g p Y - 1| + |genusCorrection P g p Y - 1| ≤
          C * ((p : ℝ) + 1) / (complexity g p : ℝ) := by
  obtain ⟨ηp, Cp, hηp, hηp1, hCp, hP⟩ := profile_linear_markings_first_order P
  obtain ⟨ηc, Cc, hηc, hηc1, hCc, hC⟩ := cusp_linear_markings_first_order P
  obtain ⟨ηg, Cg, hηg, hηg1, hCg, hG⟩ := genus_linear_markings_first_order P
  let η := min ηp (min ηc ηg)
  let C := Cp + Cc + Cg
  have hη : 0 < η := by dsimp [η]; positivity
  have hηp' : η ≤ ηp := min_le_left _ _
  have hηc' : η ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hηg' : η ≤ ηg := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, C, hη, hηp'.trans_lt hηp1, by dsimp [C]; positivity, ?_⟩
  intro g p hp hs hpη Y hY
  have hpp := hpη.trans (mul_le_mul_of_nonneg_right hηp' (Nat.cast_nonneg _))
  have hpc := hpη.trans (mul_le_mul_of_nonneg_right hηc' (Nat.cast_nonneg _))
  have hpg := hpη.trans (mul_le_mul_of_nonneg_right hηg' (Nat.cast_nonneg _))
  constructor
  · intro d hd
    have he := hP g p hp hs hpp Y hY d hd
    refine ⟨he.1, he.2.trans ?_⟩
    apply min_le_min le_rfl
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : Cp ≤ C := by dsimp [C]; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  · have he := add_le_add (hC g p hp hs hpc Y hY) (hG g p hp hs hpg Y hY)
    apply he.trans
    rw [← add_div, ← add_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [C]
    linarith
end WP
