import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary
import Mathlib.Topology.Order.LiminfLimsup

/-! The complete actual total-size bound reduces to the SINGLE theta=0
coefficient limit. This is an internal proved implication, not an external
input or completion of the original coefficient root. Its remaining premise
must be discharged by the actual cell/analytic adapter. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma actual_Fcrit_continuous : Continuous Fcrit := by
  have he:WP.V5.BC.criticalF=Fcrit:=funext criticalF_eq_native
  rw [←he]
  exact WP.V5.BC.continuous_criticalF

lemma actual_Fcrit_uniform_lower : ∃ c:ℝ, 0<c ∧ ∀ θ ∈ Icc 0 Real.pi,c ≤ Fcrit θ := by
  have hne:(Icc (0:ℝ) Real.pi).Nonempty:=⟨0,by simp only [left_mem_Icc,Real.pi_pos.le]⟩
  obtain ⟨a,ha,hmin⟩:=isCompact_Icc.exists_isMinOn hne actual_Fcrit_continuous.continuousOn
  exact ⟨Fcrit a,criticalF_native_pos a ha,fun θ hθ=>hmin hθ⟩

lemma coefficientConstant_positive : 0<coefficientConstant := by
  unfold coefficientConstant
  exact div_pos firstJ0Zero_pos (by positivity)

lemma leaf_shift_power_bound (m:ℕ) (hm:2  ≤  m) :
    ((m-1:ℕ):ℝ)^(-3/2:ℝ) ≤ 4*(m:ℝ)^(-3/2:ℝ) := by
  have hmR:(2:ℝ) ≤ m:=by exact_mod_cast hm
  have hn:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hhalf:0<(m:ℝ)/2:=by positivity
  have horder:(m:ℝ)/2 ≤ ((m-1:ℕ):ℝ):=by rw [hn];linarith
  calc
    _  ≤  ((m:ℝ)/2)^(-3/2:ℝ) := Real.rpow_le_rpow_of_nonpos hhalf horder (by norm_num)
    _ = (m:ℝ)^(-3/2:ℝ)*(2:ℝ)^(3/2:ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        show (-3/2:ℝ)=-(3/2:ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
    _  ≤  4*(m:ℝ)^(-3/2:ℝ) := by
      have hp:(2:ℝ)^(3/2:ℝ) ≤ 4:=by
        have ht:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (3/2:ℝ) ≤ 2)
        norm_num at ht
        exact ht
      nlinarith [mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (Nat.cast_nonneg m) (-3/2:ℝ))]

lemma actual_zero_coefficient_bound_of_limit
    (hlim:Tendsto (fun N:ℕ=>xiCrit^N*(treeCoefficient N 0).toReal/
      (coefficientConstant*(N:ℝ)^(-3/2:ℝ))) atTop (𝓝 1)) :
    ∃ A:ℝ, 0<A ∧ ∀ N:ℕ, 0<N →
      xiCrit^N*(treeCoefficient N 0).toReal ≤ A*(N:ℝ)^(-3/2:ℝ) := by
  obtain ⟨K,hK⟩:=hlim.bddAbove_range
  let B:ℝ:=max K 1
  have hB:0<B:=lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  refine ⟨B*coefficientConstant,mul_pos hB coefficientConstant_positive,?_⟩
  intro N hN
  have hden:0<coefficientConstant*(N:ℝ)^(-3/2:ℝ):=
    mul_pos coefficientConstant_positive (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hb:xiCrit^N*(treeCoefficient N 0).toReal/
      (coefficientConstant*(N:ℝ)^(-3/2:ℝ)) ≤ B:=
    (hK ⟨N,rfl⟩).trans (le_max_left K 1)
  have hh:=(div_le_iff₀ hden).mp hb
  simpa only [mul_assoc] using hh

lemma actual_total_size_bound_of_zero_limit
    (hlim:Tendsto (fun N:ℕ=>xiCrit^N*(treeCoefficient N 0).toReal/
      (coefficientConstant*(N:ℝ)^(-3/2:ℝ))) atTop (𝓝 1)) :
    ∃ C:ℝ, 0<C ∧ ∀ θ ∈ Ico 0 Real.pi, ∀ m:ℕ, 0 < m →
      (criticalTreeMeasure θ).real {t:FiniteTree | t.1.numLeaves+1=m} ≤
        C*(m:ℝ)^(-3/2:ℝ) := by
  obtain ⟨A,hA,hbound⟩:=actual_zero_coefficient_bound_of_limit hlim
  obtain ⟨c,hc,hcLower⟩:=actual_Fcrit_uniform_lower
  refine ⟨4*A/c,by positivity,?_⟩
  intro θ hθ m hm
  by_cases hm1:m=1
  · subst m
    simp only [Measure.real,criticalTreeMeasure_totalSize_zero,ENNReal.toReal_zero]
    positivity
  have hm2:2  ≤  m:=by omega
  rw [criticalTreeMeasure_real_totalSize θ m hm2]
  have hN:0 < m-1:=by omega
  have hNpower:0 ≤ ((m-1:ℕ):ℝ)^(-3/2:ℝ):=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmono:=actual_treeCoefficient_real_incoming_le (m-1) 0 θ le_rfl hθ.1
  have hnumer:xiCrit^(m-1)*(treeCoefficient (m-1) θ).toReal ≤
      A*((m-1:ℕ):ℝ)^(-3/2:ℝ):=
    (mul_le_mul_of_nonneg_left hmono (pow_nonneg criticalXi_native_pos.le _)).trans
      (hbound (m-1) hN)
  have hF:0<Fcrit θ:=criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩
  have hcF:c ≤ Fcrit θ:=hcLower θ ⟨hθ.1,hθ.2.le⟩
  calc
    _  ≤  (A*((m-1:ℕ):ℝ)^(-3/2:ℝ))/(Fcrit θ) :=
      div_le_div_of_nonneg_right hnumer hF.le
    _  ≤  (A*((m-1:ℕ):ℝ)^(-3/2:ℝ))/c :=
      div_le_div_of_nonneg_left (mul_nonneg hA.le hNpower) hc hcF
    _  ≤  (A*(4*(m:ℝ)^(-3/2:ℝ)))/c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (leaf_shift_power_bound m hm2) hA.le) hc.le
    _ = _ := by ring

end WP.V5.Brownian.BC.CoefficientRoot
