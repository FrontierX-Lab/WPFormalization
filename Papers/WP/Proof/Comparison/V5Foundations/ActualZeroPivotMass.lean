import Papers.WP.Proof.Comparison.ZeroMass
/-! Exact H15 for the actual all-zero linear recursion mass. The constant
is common to both exceptional marking counts and every genus/parameter. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsZeroMassProof
open Set

theorem zero_pivot_mass_uniform_bounds_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ g n : ℕ, 2 ≤ g → 1 ≤ n → ∀ Y ∈ Icc (0:ℝ) y₀,
      2/3 ≤ zeroLinearMass Y g n ∧
      (3 ≤ n → zeroLinearMass Y g n ≤ 1) ∧
      (n ≤ 2 → zeroLinearMass Y g n ≤ 1+C/(complexity g n:ℝ)) := by
  refine ⟨2,by norm_num,?_⟩
  intro g n hg hn Y hY
  let h := complexity g n
  let m := dimension g n
  let t := harmonicCoeff Y (h-1) m/harmonicCoeff Y h m
  have hh : 2 ≤ h := by dsimp only [h];unfold complexity;omega
  have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < h := by linarith
  have hd : 0 < 3*((h:ℝ)-1) := by linarith
  have ht0 : 0 ≤ t :=
    div_nonneg (harmonicCoeff_pos Y (h-1) m (by omega) hY).le
      (harmonicCoeff_pos Y h m (by omega) hY).le
  have ht1 : t ≤ 1 :=
    (div_le_one (harmonicCoeff_pos Y h m (by omega) hY)).mpr (harmonicCoeff_pred_le Y hY h m hh)
  have he : zeroLinearMass Y g n=1+((3-(n:ℝ))/(3*((h:ℝ)-1)))*t := by
    rw [zero_mass_defect Y g n hg hn hY]
    dsimp only [t,h,m]
    ring
  refine ⟨zeroMass_two_thirds Y hY g n hg hn,?_,?_⟩
  · intro hn3
    have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
    have hc : (3-(n:ℝ))/(3*((h:ℝ)-1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [he]
    linarith [mul_nonpos_of_nonpos_of_nonneg hc ht0]
  · intro hn2
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn2R : (n:ℝ) ≤ 2 := by exact_mod_cast hn2
    have hc0 : 0 ≤ (3-(n:ℝ))/(3*((h:ℝ)-1)) := div_nonneg (by linarith) hd.le
    have hc : (3-(n:ℝ))/(3*((h:ℝ)-1)) ≤ 2/(3*((h:ℝ)-1)) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have hb : 2/(3*((h:ℝ)-1)) ≤ 2/(h:ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    have ht := mul_le_mul_of_nonneg_left ht1 hc0
    rw [mul_one] at ht
    rw [he]
    change _ ≤ 1+2/(h:ℝ)
    linarith

end WP.V5.FoundationsZeroMassProof
