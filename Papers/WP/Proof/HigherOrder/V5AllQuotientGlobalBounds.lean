import Papers.WP.Proof.HigherOrder.V5AllQuotientOriginBounds
import Papers.WP.Proof.HigherOrder.V5AllCriticalUncorrectedBounds
set_option maxHeartbeats 2500000
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder.Repr2 Set Filter Asymptotics
open scoped Topology

lemma source_pole_rate_exact (j:ℕ) (hj:1 ≤ j) (x:ℝ) :
    Real.rpow (Psi x) (1-(j:ℝ))=1/(Psi x)^(j-1) := by
  have he:1-(j:ℝ)=-((j-1:ℕ):ℝ) := by rw [Nat.cast_sub hj];norm_num
  rw [he,negative_nat_rpow_eq_div]

lemma all_quotient_global_residual (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) (j:ℕ) (hj:1 ≤ j) :
    ∃ C:ℝ, 0 < C ∧ ∀ x∈Ioo (0:ℝ) xCritical,
      |uncorrectedPoissonQuotient p j x| ≤ C*(1+Real.rpow (Psi x) (1-(j:ℝ))) := by
  obtain ⟨Co,hCo,hbound⟩ := (all_quotient_origin_rate P p hp j hj).exists_pos
  obtain ⟨u,hu,hU⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
    WP.Analysis.xCritical_pos_parameter).mp hbound.bound
  let a:ℝ := min u (xCritical/2)
  have ha:a∈Ioo (0:ℝ) xCritical := by
    constructor
    · exact lt_min hu.1 (by positivity [WP.Analysis.xCritical_pos_parameter])
    · exact (min_le_right _ _).trans_lt (by linarith [WP.Analysis.xCritical_pos_parameter])
  obtain ⟨Ca,hCa,haway⟩ := actual_quotient_coefficients_uniform_away_zero p hp j a ha
  refine ⟨Co+Ca,add_pos hCo hCa,?_⟩
  intro x hx
  have hrate:0 ≤ Real.rpow (Psi x) (1-(j:ℝ)) := Real.rpow_nonneg (by
    exact (WP.V5.Stage1.NormalizedRadius.actual_mean_pos x hx).le) _
  by_cases hxa:x<a
  · have hnear := hU ⟨hx.1,hxa.trans_le (min_le_left _ _)⟩
    change |uncorrectedPoissonQuotient p j x| ≤ Co*|Real.rpow (Psi x) (1-(j:ℝ))| at hnear
    rw [abs_of_nonneg hrate] at hnear
    calc
      _ ≤ Co*Real.rpow (Psi x) (1-(j:ℝ)) := hnear
      _ ≤ (Co+Ca)*(1+Real.rpow (Psi x) (1-(j:ℝ))) := by nlinarith
  · have hh := haway x hx (le_of_not_gt hxa)
    calc
      _ ≤ Ca := hh
      _ ≤ (Co+Ca)*(1+Real.rpow (Psi x) (1-(j:ℝ))) := by nlinarith

lemma scaled_source_pole_rate (h psi:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hh:1 ≤ h) (hpsi:0 < psi) (hbudget:1 ≤ h*psi) :
    (1+Real.rpow psi (1-(j:ℝ)))/h^j ≤ 2/h := by
  have hhpos:0 < h := lt_of_lt_of_le zero_lt_one hh
  have he:1-(j:ℝ)=-((j-1:ℕ):ℝ) := by rw [Nat.cast_sub hj];norm_num
  rw [he,negative_nat_rpow_eq_div]
  have hhp:1 ≤ h^(j-1) := one_le_pow₀ hh
  have hpp:0 < psi^(j-1) := pow_pos hpsi _
  have hprod:1 ≤ h^(j-1)*psi^(j-1) := by
    simpa only [mul_pow] using (one_le_pow₀ hbudget (n:=j-1))
  have hinv:1/psi^(j-1) ≤ h^(j-1) := (div_le_iff₀ hpp).mpr (by simpa only [mul_comm] using hprod)
  have hnum:1+1/psi^(j-1) ≤ 2*h^(j-1) := by linarith
  calc
    _ ≤ (2*h^(j-1))/h^j := div_le_div_of_nonneg_right hnum (pow_nonneg hhpos.le _)
    _ = 2/h := by
      have hj':j=(j-1)+1 := by omega
      conv_lhs => arg 2;rw [hj',pow_succ]
      field_simp

lemma all_quotient_global_residual_and_scaled (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ j:ℕ, 1 ≤ j → ∃ C:ℝ, 0 < C ∧
      (∀ x∈Ioo (0:ℝ) xCritical, |uncorrectedPoissonQuotient p j x| ≤
        C*(1+Real.rpow (Psi x) (1-(j:ℝ)))) ∧
      (∀ g:ℕ, Stable g p → ∀ x∈Ioo (0:ℝ) xCritical,
        1 ≤ (complexity g p:ℝ)*Psi x →
          |uncorrectedPoissonQuotient p j x/(complexity g p:ℝ)^j| ≤ C/(complexity g p:ℝ)) := by
  intro j hj
  obtain ⟨C,hC,hR⟩ := all_quotient_global_residual P p hp j hj
  refine ⟨2*C,by positivity,?_,?_⟩
  · intro x hx
    have hrate:0 ≤ Real.rpow (Psi x) (1-(j:ℝ)) := Real.rpow_nonneg
      (WP.V5.Stage1.NormalizedRadius.actual_mean_pos x hx).le _
    exact (hR x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro g hstable x hx hbudget
    have hhNat:1 ≤ complexity g p := by unfold Stable at hstable;unfold complexity;omega
    have hh:(1:ℝ) ≤ complexity g p := by exact_mod_cast hhNat
    have hhpos:(0:ℝ) < complexity g p := lt_of_lt_of_le zero_lt_one hh
    rw [abs_div,abs_of_pos (pow_pos hhpos _)]
    calc
      _ ≤ (C*(1+Real.rpow (Psi x) (1-(j:ℝ))))/(complexity g p:ℝ)^j :=
        div_le_div_of_nonneg_right (hR x hx) (pow_nonneg hhpos.le _)
      _ = C*((1+Real.rpow (Psi x) (1-(j:ℝ)))/(complexity g p:ℝ)^j) := by ring
      _ ≤ C*(2/(complexity g p:ℝ)) := mul_le_mul_of_nonneg_left
        (scaled_source_pole_rate _ _ j hj hh (WP.V5.Stage1.NormalizedRadius.actual_mean_pos x hx) hbudget) hC.le
      _ = (2*C)/(complexity g p:ℝ) := by ring
end WP.HigherOrder.V5
