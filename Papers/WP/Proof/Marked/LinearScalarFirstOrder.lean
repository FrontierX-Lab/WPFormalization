import Papers.WP.Proof.Marked.LinearProfileFirstOrder
import Papers.WP.Proof.Marked.GrowingCusp
import Papers.WP.Proof.Marked.GenusExtensions
import Papers.WP.Proof.Marked.GenusRatio

/-! Actual dilaton and KdV transport of the NEW linear-window profile bound. -/
noncomputable section
namespace WP
open Set Filter
theorem cusp_linear_markings_first_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ g p : ℕ,
      1 ≤ p → Stable g p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y-1| ≤ C*((p:ℝ)+1)/(complexity g p:ℝ) := by
  obtain ⟨ηp, Q, hηp, hηp1, hQ, hprofile⟩ := profile_linear_markings_first_order P
  obtain ⟨U,hU,hmoment⟩ := canonicalDilatonCoefficient_succ_quadratic_abs_sum_uniform
  obtain ⟨a₀,ha₀,hA⟩ := singleMarking_A_uniform_lower
  refine ⟨ηp / 2, 2 * Q * U / a₀, by positivity, by linarith, by positivity, ?_⟩
  intro g p hp hs hpη Y hY
  let h : ℝ := complexity g p
  have hh : 0 < h := by
    dsimp [h]
    exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *; omega)
  have hc : complexity g (p+1)=complexity g p+1 := by unfold complexity;unfold Stable at hs;omega
  have hcR : (complexity g (p+1):ℝ)=h+1 := by rw [hc,Nat.cast_add,Nat.cast_one]
  have hpchild : ((p + 1 : ℕ) : ℝ) ≤ ηp * (complexity g (p + 1) : ℝ) := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_add, Nat.cast_one, hcR]
    change (p : ℝ) ≤ ηp / 2 * h at hpη
    nlinarith
  let E : ℝ := Q*((p:ℝ)+3)/h
  have hE : 0 ≤ E := by dsimp [E];positivity
  have hhead (n : ℕ) : |profile P g ((n+1)::List.replicate p 0) Y-1| ≤ E*((n:ℝ)+2)^2 := by
    have hq := hprofile g (p+1) (by omega) (by unfold Stable at *; omega) hpchild Y hY
      ((n+1)::List.replicate p 0) (by simp)
    have hb := hq.2.trans (min_le_right 1 _)
    simp only [List.sum_cons, List.sum_replicate, nsmul_zero, add_zero,
      Nat.cast_add, Nat.cast_one] at hb
    have hpoly : ((n:ℝ)+1)*((n:ℝ)+1+(p+1)+1) ≤ ((p:ℝ)+3)*((n:ℝ)+2)^2 := by
      have hpn : 0 ≤ ((p:ℝ)+2)*(n:ℝ)^2 := by positivity
      have hnn : 0 ≤ (3*(p:ℝ)+8)*(n:ℝ) := by positivity
      nlinarith only [hpn,hnn,Nat.cast_nonneg (α:=ℝ) p]
    rw [abs_sub_comm,abs_of_nonneg hq.1]
    calc
      _ ≤ Q*((n:ℝ)+1)*((n:ℝ)+1+(p+1)+1)/(complexity g (p+1):ℝ) := hb
      _ ≤ Q*(((p:ℝ)+3)*((n:ℝ)+2)^2)/(complexity g (p+1):ℝ) :=
        div_le_div_of_nonneg_right (by
          convert mul_le_mul_of_nonneg_left hpoly hQ.le using 1
          ring) (by positivity)
      _ ≤ Q*(((p:ℝ)+3)*((n:ℝ)+2)^2)/h :=
        div_le_div_of_nonneg_left (by positivity) hh (by rw [hcR];linarith)
      _ = _ := by dsimp [E];ring
  have hraw := canonical_cusp_error_of_head_bound P g p hs Y hY E U hE hhead (hmoment Y hY)
  have haY : 0 < A Y := ha₀.trans_le (hA Y hY)
  have hW : 0 < W P g (p+1) Y := W_pos P g (p+1) (by omega) (by unfold Stable at hs ⊢;omega) Y hY
  have hid : cuspCorrection P g p Y-1=
      ((complexity g p:ℝ)*W P g p Y/W P g (p+1) Y-A Y)/A Y := by
    unfold cuspCorrection
    field_simp [haY.ne',hW.ne']
  rw [hid,abs_div,abs_of_pos haY]
  calc
    _ ≤ (E*U)/A Y := div_le_div_of_nonneg_right hraw haY.le
    _ ≤ (E*U)/a₀ := div_le_div_of_nonneg_left (by positivity) ha₀ (hA Y hY)
    _ = (Q*U/a₀)*((p:ℝ)+3)/h := by dsimp [E];ring
    _ ≤ (2*Q*U/a₀)*((p:ℝ)+1)/h := by
      apply div_le_div_of_nonneg_right _ hh.le
      have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
      have he := mul_le_mul_of_nonneg_left (show (p:ℝ)+3 ≤ 2*((p:ℝ)+1) by linarith) (show 0 ≤
          Q*U/a₀ by positivity)
      convert he using 1 ; ring

end WP
