import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialBounds

/-! The original detector has degree exactly Q, including cancellation
of the potentially alternating leading terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceReview

open Finset Polynomial

private theorem alternating_partial_choose (n m : ℕ) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j * ((n+1).choose j:ℝ)) =
      (-1:ℝ)^m * (n.choose m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,show n+1=n.succ by omega,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

private theorem detector_reversed_leading_sum (Q k : ℕ) (hk : k ≤ Q) :
    (∑ j ∈ Finset.Icc k Q, (-1:ℝ)^(Q-j) * (Q.choose j:ℝ)) =
      ∑ i ∈ range (Q-k+1), (-1:ℝ)^i * (Q.choose i:ℝ) := by
  apply sum_bij (fun j _ => Q-j)
  · intro j hj
    have hJ := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj l hl he
    have hJ := Finset.mem_Icc.mp hj
    have hL := Finset.mem_Icc.mp hl
    omega
  · intro j hj
    have hJ := Finset.mem_range.mp hj
    exact ⟨Q-j,Finset.mem_Icc.mpr (by omega),by omega⟩
  · intro j hj
    rw [Nat.choose_symm (Finset.mem_Icc.mp hj).2]

/-- The original finite binomial detector has exact degree Q as soon as
the integer threshold is between one and Q. -/
theorem detectorPolynomial_natDegree_eq (a θ : ℝ) (ha : 0 < a) (Q : ℕ)
    (hk : 1 ≤ detectorIndex θ Q) (hkQ : detectorIndex θ Q ≤ Q) :
    (detectorPolynomial a θ Q).natDegree = Q := by
  let k := detectorIndex θ Q
  let u := C a⁻¹ * Polynomial.X
  let v := 1-u
  have hInv : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hu1 : u.coeff 1 = a⁻¹ := by simp [u]
  have hv1 : v.coeff 1 = -a⁻¹ := by simp [v,coeff_one,hu1]
  have hu : u.natDegree = 1 := by
    apply le_antisymm
    · exact natDegree_mul_le.trans (by simp)
    · exact le_natDegree_of_ne_zero (by rwa [hu1])
  have hv : v.natDegree = 1 := by
    apply le_antisymm
    · exact (natDegree_sub_le _ _).trans (by simp [hu])
    · exact le_natDegree_of_ne_zero (by rw [hv1]; exact neg_ne_zero.mpr hInv)
  have hUn : u ≠ 0 := by intro h; simp [h] at hu
  have hVn : v ≠ 0 := by intro h; simp [h] at hv
  have huLead : u.leadingCoeff = a⁻¹ := by rw [←coeff_natDegree,hu,hu1]
  have hvLead : v.leadingCoeff = -a⁻¹ := by rw [←coeff_natDegree,hv,hv1]
  have hTerm (j : ℕ) (hj : j ≤ Q) :
      (C (Q.choose j:ℝ) * u^j * v^(Q-j)).coeff Q =
        (a⁻¹)^Q*((-1:ℝ)^(Q-j)*(Q.choose j:ℝ)) := by
    have hc : C (Q.choose j:ℝ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast (Nat.choose_pos hj).ne')
    have hDeg : (C (Q.choose j:ℝ) * u^j * v^(Q-j)).natDegree = Q := by
      rw [natDegree_mul (mul_ne_zero hc (pow_ne_zero _ hUn)) (pow_ne_zero _ hVn),
        natDegree_mul hc (pow_ne_zero _ hUn),natDegree_C,natDegree_pow,natDegree_pow,hu,hv]
      simp only [mul_one,zero_add,Nat.add_sub_of_le hj]
    have he : (C (Q.choose j:ℝ)*u^j*v^(Q-j)).coeff Q =
        (C (Q.choose j:ℝ)*u^j*v^(Q-j)).leadingCoeff := by
      simpa only [hDeg] using (coeff_natDegree :
        (C (Q.choose j:ℝ)*u^j*v^(Q-j)).coeff (C (Q.choose j:ℝ)*u^j*v^(Q-j)).natDegree = _)
    rw [he,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_pow,leadingCoeff_pow,huLead,hvLead]
    have hPow := pow_add (a⁻¹) j (Q-j)
    rw [Nat.add_sub_of_le hj] at hPow
    have hSign : -a⁻¹ = (-1:ℝ)*a⁻¹ := by ring
    rw [hPow,hSign,mul_pow]
    ring
  have hCoeff : (detectorPolynomial a θ Q).coeff Q =
      (a⁻¹)^Q * ∑ i ∈ range (Q-k+1), (-1:ℝ)^i * (Q.choose i:ℝ) := by
    rw [←detector_reversed_leading_sum Q k hkQ, mul_sum]
    change (∑ j ∈ Finset.Icc k Q, C (Q.choose j:ℝ)*u^j*v^(Q-j)).coeff Q = _
    rw [finsetSum_coeff]
    exact sum_congr rfl fun j hj => hTerm j (Finset.mem_Icc.mp hj).2
  have hAltNonzero : (∑ i ∈ range (Q-k+1), (-1:ℝ)^i * (Q.choose i:ℝ)) ≠ 0 := by
    cases Q with
    | zero => omega
    | succ n =>
      rw [alternating_partial_choose]
      have hm : n+1-k ≤ n := by omega
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast (Nat.choose_pos hm).ne')
  apply le_antisymm (detectorPolynomial_natDegree_le a θ Q)
  apply le_natDegree_of_ne_zero
  rw [hCoeff]
  exact mul_ne_zero (pow_ne_zero _ hInv) hAltNonzero

end WP.V5.Spectral.ActualTraceReview
