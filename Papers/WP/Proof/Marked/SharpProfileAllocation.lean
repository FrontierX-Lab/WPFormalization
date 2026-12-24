import Papers.WP.Proof.Marked.SharpProfileChildWeight

/-! Allocating an expansion order between a scalar factor and one genuine
profile child preserves the sharp count and complexity budget. -/

noncomputable section
namespace WP.Analysis

/-- Multiplying a lower-order child profile by its scalar factor and its
adjacent recursion count preserves the separate marking and degree powers. -/
theorem sharp_profile_allocated_child_count (p p' D D' l M : ℝ) (k r L : ℕ)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hD : 0 ≤ D) (hD' : 0 ≤ D') (hl : 0 ≤ l)
    (hM : 1 ≤ M) (hk : k + r + 1 ≤ L) (hpStep : p' ≤ p + 1) (hDStep : D' ≤ D + l) :
    (2*D+p+2*l+1)*(p+M*L)^r*((p'+M*k)^k*(D'+M*k)^(2*k)) ≤
      (2*l+4)*(p+M*L)^L*(D+M*L)^(2*L-1)*Real.exp (2*l/M) := by
  let K := p+M*(L:ℝ)
  let X := D+M*(L:ℝ)
  let E := Real.exp (2*l/M)
  let N := 2*D+p+2*l+1
  have hL : 1 ≤ L := by omega
  have hML : 1 ≤ M*(L:ℝ) := one_le_mul_of_one_le_of_one_le hM (by exact_mod_cast hL)
  have hK : 1 ≤ K := by unfold K; linarith only [hp,hML]
  have hX : 1 ≤ X := by unfold X; linarith only [hD,hML]
  have hN : 0 ≤ N := by unfold N; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hChild := sharp_profile_child_weight p p' D D' l M k L hp hp' hD hD' hl hM
    (by omega) hpStep hDStep
  have hCount := sharp_profile_neighbor_count p D l M L hp hD hl hM hL
  change N*K^r*((p'+M*k)^k*(D'+M*k)^(2*k)) ≤ (2*l+4)*K^L*X^(2*L-1)*E
  calc
    _ ≤ N*K^r*(K^k*X^(2*k)*E) :=
      mul_le_mul_of_nonneg_left hChild (mul_nonneg hN (pow_nonneg (by linarith) _))
    _ = N*K^(r+k)*X^(2*k)*E := by rw [pow_add]; ring
    _ ≤ N*K^(L-1)*X^(2*(L-1))*E := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) hN)
        (pow_le_pow_right₀ hX (by omega)) (pow_nonneg (by linarith) _) (by positivity)) hE
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount hE

/-- Passing from the parent complexity to a child with bounded loss costs
one fixed factor, uniformly in the expansion order. -/
theorem sharp_child_inverse_complexity (h a : ℝ) (k : ℕ)
    (hh : 0 < h) (ha : 0 ≤ a) (hSmall : 2*a ≤ h) (hOrder : (k:ℝ)*a ≤ h) :
    (1/(h-a))^k ≤ Real.exp 2*(1/h)^k := by
  have hChild : 0 < h-a := by linarith
  have he : h/(h-a) = a/(h-a)+1 := by
    field_simp [hChild.ne']
    ring
  have hRatio : h/(h-a) ≤ Real.exp (a/(h-a)) := by
    rw [he]
    exact Real.add_one_le_exp _
  have hPow : (h/(h-a))^k ≤ Real.exp 2 := by
    calc
      _ ≤ (Real.exp (a/(h-a)))^k := pow_le_pow_left₀ (by positivity) hRatio _
      _ = Real.exp ((k:ℝ)*(a/(h-a))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hChild).mpr
        linarith
  have hFactor : 1/(h-a) = (h/(h-a))*(1/h) := by field_simp [hh.ne',hChild.ne']
  rw [hFactor,mul_pow]
  exact mul_le_mul_of_nonneg_right hPow (by positivity)

end WP.Analysis
