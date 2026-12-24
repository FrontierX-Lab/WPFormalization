import Papers.WP.Proof.Marked.LinearGenusFirstOrder
import Papers.WP.Proof.Marked.PrefactorRatios
import Papers.WP.Proof.Volumes.IndependentCuspRatios

/-! Actual merger and handle prefactors in the linear marking window. Both
ratios lose only one power of the parent number of markings at second order. -/

noncomputable section
namespace WP
open Set

set_option maxHeartbeats 800000 in
-- Both exact ratios are converted from the same shifted factor.
theorem linear_boundary_prefactors (P : PsiTheory) :
    ∃ η E B : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < E ∧ 0 < B ∧ ∀ g p : ℕ,
      2 ≤ g → 1 ≤ p → (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      let h := (complexity g p:ℝ)
      let r₁ := W P g (p-1) Y/W P g p Y
      let r₂ := W P (g-1) (p+1) Y/W P g p Y
      0 ≤ r₁ ∧ 0 ≤ r₂ ∧ |r₁-A Y/h| ≤ E*((p:ℝ)+2)/h^2 ∧
        |r₂-A Y/h| ≤ E*((p:ℝ)+2)/h^2 ∧ r₁ ≤ B/h ∧ r₂ ≤ B/h := by
  obtain ⟨η₀,C,hη₀,hη₀₁,hC,hLinear⟩ := linear_marking_first_order P
  obtain ⟨M,hM,hUpper⟩ := genusExtension_A_uniform_upper
  obtain ⟨E₁,hE₁,G₁,hOneMerge⟩ := W_merge_prefactor_second_order P 1 le_rfl
  obtain ⟨E₂,hE₂,G₂,hOneHandle⟩ := W_handle_prefactor_second_order P 1 le_rfl
  obtain ⟨G₀,hZero⟩ := W_eventually_pos_all P 0
  let η := min (η₀/4) (1/(4*((G₀+G₁+G₂+2:ℕ):ℝ)))
  let D := 2*C+2*C+2*C*(2*C)
  let E := 2*D*M+2*M+E₁+E₂
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ η₀/4 := min_le_left _ _
  have hη₂ : η ≤ 1/(4*((G₀+G₁+G₂+2:ℕ):ℝ)) := min_le_right _ _
  have hηq : η ≤ 1/4 := hη₁.trans (by linarith)
  refine ⟨η,E,M+E,hη,hηq,hE,by positivity,?_⟩
  intro g p hg hp hwin Y hY
  let h : ℝ := complexity g p
  let K : ℝ := (p:ℝ)+2
  let r₁ := W P g (p-1) Y/W P g p Y
  let r₂ := W P (g-1) (p+1) Y/W P g p Y
  change 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ |r₁-A Y/h| ≤ E*K/h^2 ∧
    |r₂-A Y/h| ≤ E*K/h^2 ∧ r₁ ≤ (M+E)/h ∧ r₂ ≤ (M+E)/h
  have hh : 2 ≤ h := by
    unfold h
    exact_mod_cast (show 2 ≤ complexity g p by unfold complexity; omega)
  have hh0 : 0 < h := by linarith
  have hK : 1 ≤ K := (le_add_of_nonneg_left (Nat.cast_nonneg p)).trans' (by norm_num)
  have hKh : K ≤ h := hwin.trans ((mul_le_mul_of_nonneg_right hηq hh0.le).trans (by linarith))
  have hA : 0 < A Y := div_pos (Analysis.barH_one_re_pos Y hY) (by norm_num)
  have hAbs : |A Y| ≤ M := by rw [abs_of_pos hA]; exact hUpper Y hY
  have hMain : 0 < W P g p Y := W_pos P g p hp (by unfold Stable; omega) Y hY
  have hOneLarge (hp1 : p=1) : G₀ ≤ g ∧ G₁ ≤ g ∧ G₂ ≤ g := by
    subst p
    have hbig : (1:ℝ) ≤ (1/(4*((G₀+G₁+G₂+2:ℕ):ℝ)))*h :=
      hK.trans (hwin.trans (mul_le_mul_of_nonneg_right hη₂ hh0.le))
    have hcomp : 4*((G₀+G₁+G₂+2:ℕ):ℝ) ≤ h := by
      have hf : (0:ℝ) < 4*((G₀+G₁+G₂+2:ℕ):ℝ) := by positivity
      rw [one_div, ← div_eq_inv_mul] at hbig
      linarith [(le_div_iff₀ hf).mp hbig]
    have hcompN : 4*(G₀+G₁+G₂+2) ≤ complexity g 1 := by
      unfold h at hcomp
      exact_mod_cast hcomp
    unfold complexity at hcompN
    omega
  have hr₁ : 0 ≤ r₁ := by
    apply div_nonneg _ hMain.le
    by_cases hp1 : p=1
    · simpa [hp1] using (hZero g (hOneLarge hp1).1 Y hY).le
    · exact W_nonneg P g (p-1) (by omega) Y hY
  have hr₂ : 0 ≤ r₂ := div_nonneg (W_nonneg P (g-1) (p+1) (by omega) Y hY) hMain.le
  have errors : |r₁-A Y/h| ≤ E*K/h^2 ∧ |r₂-A Y/h| ≤ E*K/h^2 := by
    by_cases hp1 : p=1
    · obtain ⟨_, hg₁, hg₂⟩ := hOneLarge hp1
      subst p
      constructor
      · exact (hOneMerge g hg₁ Y hY).trans (div_le_div_of_nonneg_right
          ((show E₁ ≤ E by dsimp [E]; nlinarith [mul_pos hD hM]).trans
            (le_mul_of_one_le_right hE.le hK)) (sq_nonneg h))
      · exact (hOneHandle g hg₂ Y hY).trans (div_le_div_of_nonneg_right
          ((show E₂ ≤ E by dsimp [E]; nlinarith [mul_pos hD hM]).trans
            (le_mul_of_one_le_right hE.le hK)) (sq_nonneg h))
    · have hp₂ : 1 ≤ p-1 := by omega
      have hs : Stable g (p-1) := by unfold Stable; omega
      have hchild : (complexity g (p-1):ℝ) = h-1 := by
        have hN : complexity g p = complexity g (p-1)+1 := by unfold complexity; omega
        unfold h
        rw [hN,Nat.cast_add,Nat.cast_one]
        ring
      have hpr : ((p-1:ℕ):ℝ) ≤ K := by
        unfold K
        rw [Nat.cast_sub hp,Nat.cast_one]
        linarith
      have hpr' : ((p-1:ℕ):ℝ)+1 ≤ K := by
        unfold K
        rw [Nat.cast_sub hp,Nat.cast_one]
        linarith
      have hhalf : η₀/4*h ≤ η₀*(h-1) := by
        nlinarith only [mul_nonneg hη₀.le (show 0 ≤ 3*h-4 by linarith)]
      have hchildWin : ((p-1:ℕ):ℝ) ≤ η₀*(complexity g (p-1):ℝ) := by
        rw [hchild]
        exact hpr.trans (hwin.trans ((mul_le_mul_of_nonneg_right hη₁ hh0.le).trans hhalf))
      let a := cuspCorrection P g (p-1) Y
      let b := genusCorrection P g (p-1) Y
      have hW : 0 < W P g (p-1) Y := W_pos P g (p-1) hp₂ hs Y hY
      have ha : (h-1)*r₁ = A Y*a := by
        unfold a cuspCorrection r₁
        rw [hchild,show p-1+1=p by omega]
        field_simp [hA.ne']
      have hb : (h-1)*r₂ = A Y*(a*b) := by
        rw [show r₂ = r₁*b by
          unfold b r₂ r₁
          rw [genusCorrection_of_pos P g (p-1) Y (by omega),show p-1+2=p+1 by omega]
          field_simp [hW.ne']]
        rw [← mul_assoc,ha,mul_assoc]
      have hBoth := (hLinear g (p-1) hp₂ hs hchildWin Y hY).2
      rw [hchild] at hBoth
      have hSmall : C*(((p-1:ℕ):ℝ)+1)/(h-1) ≤ (2*C)/(h/K) := by
        have hh₁ : 0 < h-1 := by linarith
        have hKb : 0 < K := by linarith
        rw [div_div_eq_mul_div]
        apply (div_le_div_iff₀ hh₁ hh0).mpr
        have he := mul_le_mul_of_nonneg_left hpr' hC.le
        have hf := mul_le_mul_of_nonneg_right he hh0.le
        have hk := mul_le_mul_of_nonneg_left (show h ≤ 2*(h-1) by linarith)
          (mul_nonneg hC.le hKb.le)
        nlinarith only [hf,hk]
      have har : |a-1| ≤ (2*C)/(h/K) := (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hBoth.trans hSmall)
      have hbr : |b-1| ≤ (2*C)/(h/K) := (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hBoth.trans hSmall)
      have ht : 1 ≤ h/K := (le_div_iff₀ (by linarith : 0 < K)).mpr (by simpa using hKh)
      have hpErr : |a*b-1| ≤ D/(h/K) :=
        volume_ratio_error_product_independent a b (2*C) (2*C) (h/K) ht
          (by positivity) (by positivity) har hbr
      have haErr : |a-1| ≤ D/(h/K) := har.trans
        (div_le_div_of_nonneg_right (by dsimp [D]; nlinarith [sq_nonneg C]) (by positivity))
      have prefactor (r w : ℝ) (he : (h-1)*r = A Y*w) (hw : |w-1| ≤ D/(h/K)) :
          |r-A Y/h| ≤ E*K/h^2 := by
        have he' : |(h-1)*r-A Y| ≤ (D*M)/(h/K) := by
          rw [he, ← mul_sub_one, abs_mul, abs_of_pos hA]
          calc
            _ ≤ M*(D/(h/K)) := mul_le_mul (hUpper Y hY) hw (abs_nonneg _) hM.le
            _ = (D*M)/(h/K) := by ring
        have hle : h ≤ K*(h/K) := le_of_eq (by
          have hK0 : K ≠ 0 := by linarith
          field_simp [hK0])
        have hb := Analysis.first_order_cusp_to_second_order r (A Y) h (h/K) (D*M) M K
          hh (by positivity) (by positivity) hM.le hle hAbs he'
        exact hb.trans (div_le_div_of_nonneg_right (by
          have hMK := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*M by positivity)
          dsimp [E]
          nlinarith only [hMK, mul_nonneg hE₁.le (show 0 ≤ K by linarith),
            mul_nonneg hE₂.le (show 0 ≤ K by linarith)]) (sq_nonneg h))
      exact ⟨prefactor r₁ a ha haErr, prefactor r₂ (a*b) hb hpErr⟩
  have ratio (r : ℝ) (he : |r-A Y/h| ≤ E*K/h^2) : r ≤ (M+E)/h := by
    have hEr : E*K/h^2 ≤ E/h := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hh0) hh0).mpr
      have he := mul_le_mul_of_nonneg_left hKh (mul_nonneg hE.le hh0.le)
      nlinarith only [he]
    rw [add_div]
    linarith [(abs_le.mp he).2, div_le_div_of_nonneg_right (hUpper Y hY) hh0.le]
  exact ⟨hr₁,hr₂,errors.1,errors.2,ratio r₁ errors.1,ratio r₂ errors.2⟩

end WP
