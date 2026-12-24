import Papers.WP.Proof.HigherOrder.V5FiniteComplexPrefix

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma shifted_triple_monomial (f h g : PowerSeries ℂ) (i1 i2 k : ℕ) :
    ((1-PowerSeries.X : PowerSeries ℂ)⁻¹)*
        (PowerSeries.C (PowerSeries.coeff i1 f)*ComplexCanonical.shiftVariable 1^i1)*
        (PowerSeries.C (PowerSeries.coeff i2 h)*PowerSeries.X^i2)*
        (PowerSeries.C (PowerSeries.coeff k g)*ComplexCanonical.shiftVariable 1^k) =
      PowerSeries.C (PowerSeries.coeff i1 f*PowerSeries.coeff i2 h*PowerSeries.coeff k g)*
        PowerSeries.X^(i1+i2+k)*((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k) := by
  simp only [ComplexCanonical.shiftVariable,map_one,one_mul,mul_pow,map_mul,pow_add,pow_one]
  ring

lemma finite_shifted_triple_extraction (f h g : PowerSeries ℂ) (N J : ℕ) (hNJ : N < J) :
    PowerSeries.coeff N (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)*
      ComplexCanonical.complexityShift 1 f*h*ComplexCanonical.complexityShift 1 g) =
      ∑ i1 ∈ Finset.range J, ∑ i2 ∈ Finset.range J, ∑ k ∈ Finset.range J,
        if i1+i2+k ≤ N then PowerSeries.coeff i1 f*PowerSeries.coeff i2 h*PowerSeries.coeff k g*
          PowerSeries.coeff (N-(i1+i2+k)) (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0 := by
  have hpref := (((ComplexPrefix.refl J ((1-PowerSeries.X : PowerSeries ℂ)⁻¹)).mul
      ((complexFiniteJet_prefix J f).shift 1)).mul (complexFiniteJet_prefix J h)).mul
        ((complexFiniteJet_prefix J g).shift 1)
  rw [hpref N hNJ,complex_shift_finite_jet,complex_shift_finite_jet]
  unfold complexFiniteJet
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext i2
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i1 hi1
  apply Finset.sum_congr rfl
  intro i2 hi2
  apply Finset.sum_congr rfl
  intro k hk
  rw [shifted_triple_monomial,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  split_ifs <;>simp

lemma finite_shifted_triple_grouped (f h g : PowerSeries ℂ) (N J : ℕ) (hNJ : N < J) :
    PowerSeries.coeff N (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)*
      ComplexCanonical.complexityShift 1 f*h*ComplexCanonical.complexityShift 1 g) =
      ∑ i ∈ Finset.range J, ∑ k ∈ Finset.range J, ∑ q ∈ Finset.range J,
        if i+k+q=N then ∑ i1 ∈ Finset.range (i+1),
          PowerSeries.coeff i1 f*PowerSeries.coeff (i-i1) h*PowerSeries.coeff k g*
            PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0 := by
  rw [finite_shifted_triple_extraction f h g N J hNJ]
  have htriangle :
      (∑ i1 ∈ Finset.range J, ∑ i2 ∈ Finset.range J, ∑ k ∈ Finset.range J,
        if i1+i2+k ≤ N then PowerSeries.coeff i1 f*PowerSeries.coeff i2 h*PowerSeries.coeff k g*
          PowerSeries.coeff (N-(i1+i2+k)) (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0) =
      ∑ i ∈ Finset.range J, ∑ i1 ∈ Finset.range (i+1), ∑ k ∈ Finset.range J,
        if i+k ≤ N then PowerSeries.coeff i1 f*PowerSeries.coeff (i-i1) h*PowerSeries.coeff k g*
          PowerSeries.coeff (N-(i+k)) (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0 := by
    have hh := finite_scalar_pair_grouping J (fun i1 i2 => ∑ k ∈ Finset.range J,
      if i1+i2+k ≤ N then PowerSeries.coeff i1 f*PowerSeries.coeff i2 h*PowerSeries.coeff k g*
        PowerSeries.coeff (N-(i1+i2+k)) (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0)
    convert hh using 1
    · apply Finset.sum_congr rfl
      intro i1 hi1
      apply Finset.sum_congr rfl
      intro i2 hi2
      by_cases hi : i1+i2 < J
      · simp [hi]
      · simp only [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro k hk
        rw [ite_eq_right (by omega)]
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro i1 hi1
      have hi1' := Finset.mem_range.mp hi1
      have he : i1+(i-i1)=i := by omega
      rw [he]
  rw [htriangle]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hq : ∀ i1 ∈ Finset.range (i+1),
      (if i+k ≤ N then PowerSeries.coeff i1 f*PowerSeries.coeff (i-i1) h*PowerSeries.coeff k g*
        PowerSeries.coeff (N-(i+k)) (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0) =
      ∑ q ∈ Finset.range J, if i+k+q=N then
        PowerSeries.coeff i1 f*PowerSeries.coeff (i-i1) h*PowerSeries.coeff k g*
          PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0 := by
    intro i1 hi1
    by_cases hik : i+k ≤ N
    · rw [ite_eq_left hik,Finset.sum_eq_single (N-(i+k))]
      · rw [ite_eq_left (by omega)]
      · intro q hq hne
        rw [ite_eq_right (by omega)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hik]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs <;>simp

lemma linear_shifted_coefficient_extraction (A : ℂ) (f h g : PowerSeries ℂ) (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (PowerSeries.C A*ComplexCanonical.shiftVariable 1*
      ComplexCanonical.complexityShift 1 f*h*ComplexCanonical.complexityShift 1 g) =
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then ∑ i1 ∈ Finset.range (i+1),
          A*PowerSeries.coeff i1 f*PowerSeries.coeff (i-i1) h*PowerSeries.coeff k g*
            PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i1+k)) else 0 := by
  have he : PowerSeries.C A*ComplexCanonical.shiftVariable 1*
      ComplexCanonical.complexityShift 1 f*h*ComplexCanonical.complexityShift 1 g =
      PowerSeries.C A*(PowerSeries.X^1*(((1-PowerSeries.X : PowerSeries ℂ)⁻¹)*
        ComplexCanonical.complexityShift 1 f*h*ComplexCanonical.complexityShift 1 g)) := by
    simp only [ComplexCanonical.shiftVariable,map_one,one_mul,pow_one]
    ring
  rw [he,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left hj,
    finite_shifted_triple_grouped f h g (j-1) j (by omega)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i1 hi1
    ring
  · simp

lemma linear_merger_coefficient_extraction (A : ℂ) (f g : PowerSeries ℂ) (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (PowerSeries.C A*ComplexCanonical.shiftVariable 1*
      ComplexCanonical.complexityShift 1 f*ComplexCanonical.complexityShift 1 g) =
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then
          A*PowerSeries.coeff i f*PowerSeries.coeff k g*
            PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i+k)) else 0 := by
  have ht := linear_shifted_coefficient_extraction A f 1 g j hj
  rw [mul_one] at ht
  rw [ht]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i1 hi1 hne
      have hi1' := Finset.mem_range.mp hi1
      have hdiff : i-i1 ≠ 0 := by omega
      simp only [PowerSeries.coeff_one,ite_eq_right hdiff,mul_zero,zero_mul]
    · simp
  · rfl

end WP.HigherOrder.V5
