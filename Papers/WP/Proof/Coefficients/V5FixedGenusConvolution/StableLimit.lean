import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Endpoint
import Papers.WP.Proof.Analysis.GammaLaplaceProof

/-! Stable coefficient convolution in Appendix U.2. The positive Gamma
coefficient model gives the same Beta constant as the simplex integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter Finset Real Asymptotics WP.V5.Stage1.CapProductTails WP.V5.Stage1.SphereCap
open scoped BigOperators Topology

namespace WP.V5.FixedGenusConvolution

private def gammaCoefficient (a : ℝ) (n : ℕ) : ℝ := Gamma (a+n) / (Gamma a * n.factorial)

private lemma gammaCoefficient_zero (a : ℝ) (ha : 0 < a) : gammaCoefficient a 0 = 1 := by
  simp [gammaCoefficient, (Gamma_pos_of_pos ha).ne']

private lemma gammaCoefficient_recurrence (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ((n:ℝ)+1) * gammaCoefficient a (n+1) = (a+n) * gammaCoefficient a n := by
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  have hG := (Gamma_pos_of_pos ha).ne'
  have hGn : a+(n:ℝ) ≠ 0 := by positivity
  simp only [gammaCoefficient, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  rw [←add_assoc,Gamma_add_one hGn]
  field_simp

private lemma gammaCoefficient_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∑ i ∈ range (n+1), gammaCoefficient a i * gammaCoefficient b (n-i) = gammaCoefficient (a+b) n := by
  induction n with
  | zero => simp [gammaCoefficient_zero,ha,hb,add_pos ha hb]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [gammaCoefficient_recurrence (a+b) (add_pos ha hb)]
    rw [mul_sum]
    let f := fun i : ℕ => (i:ℝ) * gammaCoefficient a i * gammaCoefficient b (n+1-i)
    let h := fun i : ℕ => gammaCoefficient a i * (((n+1-i:ℕ):ℝ) * gammaCoefficient b (n+1-i))
    have he : (∑ i ∈ range (n+1+1), ((n:ℝ)+1) * (gammaCoefficient a i * gammaCoefficient b (n+1-i))) =
        (∑ i ∈ range (n+1+1),f i) + ∑ i ∈ range (n+1+1),h i := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n+1 := by simpa only [mem_range,Nat.lt_succ_iff] using hi
      dsimp only [f,h]
      rw [Nat.cast_sub hi', Nat.cast_add, Nat.cast_one]
      ring
    rw [he,sum_range_succ' f,sum_range_succ h]
    have hf0 : f 0 = 0 := by simp [f]
    have hhn : h (n+1) = 0 := by simp [h]
    rw [hf0, hhn, add_zero, add_zero, ←sum_add_distrib, ←ih, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    have hsub : n+1-i = (n-i)+1 := by omega
    have hsub' : n+1-(i+1)=n-i := by omega
    dsimp only [f,h]
    simp only [hsub',hsub,Nat.cast_add,Nat.cast_one]
    rw [gammaCoefficient_recurrence a ha i,gammaCoefficient_recurrence b hb (n-i),Nat.cast_sub hi']
    ring

private lemma gammaCoefficient_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => gammaCoefficient a n / powerTail (a-1) n) atTop (𝓝 (1/Gamma a)) := by
  have ht := ((continuous_exp.continuousAt.tendsto.comp
    (WP.Analysis.gammaRatioLog_translate_tendsto (a-1) 0 1)).div_const (Gamma a))
  simp only [exp_zero,Function.comp_def] at ht
  apply ht.congr
  intro n
  have hn1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hna : (0:ℝ) < a + (n:ℝ) := by positivity
  have he : 1 + (n:ℝ) + (a-1) = a+n := by ring
  have he' : 1 + (n:ℝ) + 0 = (n:ℝ)+1 := by ring
  dsimp only [WP.Analysis.gammaRatioLog, gammaCoefficient, powerTail]
  rw [he,he',sub_zero,add_comm 1 (n:ℝ),exp_sub,exp_sub,
    exp_log (Gamma_pos_of_pos hna),exp_log (Gamma_pos_of_pos hn1),
    mul_comm (a-1),←rpow_def_of_pos hn1,Gamma_nat_eq_factorial]
  rw [div_div,div_div,div_div]
  congr 1
  ring

private def coefficientConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), f j*g (n-j)

private lemma coefficientConvolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    coefficientConvolution f g n = coefficientConvolution g f n := by
  unfold coefficientConvolution
  rw [← sum_range_reflect (fun j => f j*g (n-j)) (n+1)]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  rw [Nat.add_sub_cancel_right, Nat.sub_sub_self hjn, mul_comm]

private lemma coefficient_ratio_shift_tendsto_zero (a b : ℝ) (ha : 0 < a) (j : ℕ) :
    Tendsto (fun n => powerTail (b-1) (n-j)/powerTail (a+b-1) n) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => powerTail (-a) n) atTop (𝓝 0) := by
    simpa only [powerTail,Function.comp_def] using
      (tendsto_rpow_neg_atTop ha).comp
        (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1:ℝ) tendsto_natCast_atTop_atTop)
  have h := (shifted_powerTail_ratio (b-1) j).mul hz
  simp only [mul_zero] at h
  apply h.congr
  intro n
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  dsimp only [powerTail]
  rw [show a+b-1 = (b-1)+a by ring, rpow_add hn, rpow_neg hn.le]
  ring

private lemma stable_convolution_error_tendsto_zero (a b C : ℝ) (f g : ℕ → ℝ)
    (ha : a=(1/2:ℝ) ∨ 1 ≤ a) (hb : b=(1/2:ℝ) ∨ 1 ≤ b) (hC : 0 ≤ C)
    (hF : Tendsto (fun n => f n/powerTail (a-1) n) atTop (𝓝 0))
    (hG : ∀ n, |g n| ≤ C*powerTail (b-1) n) :
    Tendsto (fun n => coefficientConvolution f g n/powerTail (a+b-1) n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2*(8*C+1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hF δ hδ)
  have hnF (j : ℕ) (hj : N ≤ j) : |f j| ≤ δ*powerTail (a-1) j := by
    have h := hN j hj
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (powerTail_pos _ _)] at h
    exact (div_lt_iff₀ (powerTail_pos _ _)).mp h |>.le
  let head := fun n : ℕ => ∑ j ∈ range N, |f j| * C * (powerTail (b-1) (n-j)/powerTail (a+b-1) n)
  have hhead : Tendsto head atTop (𝓝 0) := by
    have ha' : 0 < a := by rcases ha with h | h <;> linarith
    have ht (j : ℕ) : Tendsto (fun n => |f j| * C * (powerTail (b-1) (n-j)/powerTail (a+b-1) n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (coefficient_ratio_shift_tendsto_zero a b ha' j).const_mul (|f j| * C)
    simpa only [head,sum_const_zero] using tendsto_finsetSum (range N) (fun j _ => ht j)
  filter_upwards [Metric.tendsto_nhds.mp hhead (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  have hAbs : |coefficientConvolution f g n| ≤
      δ * C * (8 * powerTail (a+b-1) n) + head n * powerTail (a+b-1) n := by
    unfold coefficientConvolution
    calc
      _ ≤ ∑ j ∈ range (n+1), |f j*g (n-j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (n+1), (δ*C*(powerTail (a-1) j*powerTail (b-1) (n-j)) +
          if j < N then |f j| * C * powerTail (b-1) (n-j) else 0) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        have hterm := mul_le_mul_of_nonneg_left (hG (n-j)) (abs_nonneg (f j))
        by_cases hj : j < N
        · rw [ite_eq_left hj]
          have h0 := mul_nonneg (mul_nonneg hδ.le hC)
            (mul_nonneg (powerTail_pos (a-1) j).le (powerTail_pos (b-1) (n-j)).le)
          linarith [show |f j| * (C * powerTail (b-1) (n-j)) = |f j| * C * powerTail (b-1) (n-j) by ring]
        · rw [ite_eq_right hj,add_zero]
          have hterm' := mul_le_mul_of_nonneg_right (hnF j (le_of_not_gt hj))
            (mul_nonneg hC (powerTail_pos (b-1) (n-j)).le)
          exact hterm.trans (hterm'.trans_eq (by ring))
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (stable_power_convolution_bound a b ha hb n) (mul_nonneg hδ.le hC)
        · rw [←sum_filter]
          calc
            _ ≤ ∑ j ∈ range N, |f j| * C * powerTail (b-1) (n-j) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro j hj
                exact mem_range.mpr (mem_filter.mp hj).2
              · intro j _ _
                exact mul_nonneg (mul_nonneg (abs_nonneg _) hC) (powerTail_pos _ _).le
            _ = _ := by
              dsimp only [head]
              rw [sum_mul]
              apply sum_congr rfl
              intro j _
              field_simp [(powerTail_pos (a+b-1) n).ne']
  rw [abs_div,abs_of_pos (powerTail_pos _ _)]
  apply (div_lt_iff₀ (powerTail_pos _ _)).mpr
  refine hAbs.trans_lt ?_
  have hδbound : δ * (8*C) ≤ ε/2 := by
    dsimp only [δ]
    have h0 : 0 < 2*(8*C+1) := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ h0).mpr
    field_simp
    nlinarith
  have hhead' : head n < ε/2 := (le_abs_self _).trans_lt hn
  calc
    _ = (δ*(8*C)+head n)*powerTail (a+b-1) n := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hδbound,hhead']) (powerTail_pos _ _)

private lemma stable_gamma_error (a A : ℝ) (f : ℕ → ℝ) (ha : 0 < a)
    (hf : Tendsto (fun n => f n/powerTail (a-1) n) atTop (𝓝 A)) :
    Tendsto (fun n => (f n-(A*Gamma a)*gammaCoefficient a n)/powerTail (a-1) n) atTop (𝓝 0) := by
  have h := hf.sub ((gammaCoefficient_limit a ha).const_mul (A*Gamma a))
  have he : A-(A*Gamma a)*(1/Gamma a) = 0 := by field_simp [(Gamma_pos_of_pos ha).ne']; ring
  rw [he] at h
  apply h.congr
  intro n
  rw [sub_div]
  ring

/-- Critical coefficient convolution with the exact Beta factor. The two
power asymptotics and envelopes have the full admissible fixed WP exponent
class, including either or both planar singular factors. -/
theorem stable_convolution_limit (a b A B D : ℝ) (f g : ℕ → ℝ)
    (ha : a=(1/2:ℝ) ∨ 1 ≤ a) (hb : b=(1/2:ℝ) ∨ 1 ≤ b)
    (hD : 0 ≤ D) (hgb : ∀ n, |g n| ≤ D*powerTail (b-1) n)
    (hf : Tendsto (fun n => f n/powerTail (a-1) n) atTop (𝓝 A))
    (hg : Tendsto (fun n => g n/powerTail (b-1) n) atTop (𝓝 B)) :
    Tendsto (fun n => (∑ i ∈ range (n+1), f i*g (n-i))/powerTail (a+b-1) n) atTop
      (𝓝 (A*B* (Gamma a*Gamma b/Gamma (a+b)))) := by
  have hap : 0 < a := by rcases ha with h | h <;> linarith
  have hbp : 0 < b := by rcases hb with h | h <;> linarith
  let M := A*Gamma a
  let N := B*Gamma b
  let e := fun n => f n-M*gammaCoefficient a n
  let d := fun n => g n-N*gammaCoefficient b n
  have hpow (n : ℕ) := (powerTail_pos (a-1) n).ne'
  have hGa := gammaCoefficient_limit a hap
  have hO := Asymptotics.isBigO_of_div_tendsto_nhds (f := gammaCoefficient a) (g := powerTail (a-1))
    (Eventually.of_forall (fun n h => (hpow n h).elim)) _ hGa
  obtain ⟨C,hC,hmajor⟩ := bound_of_isBigO_nat_atTop hO
  have hmaj (n : ℕ) : |gammaCoefficient a n| ≤ C*powerTail (a-1) n := by
    simpa only [Real.norm_eq_abs,abs_of_pos (powerTail_pos _ _)] using hmajor (hpow n)
  have h1 := stable_convolution_error_tendsto_zero a b D e g ha hb hD (stable_gamma_error a A f hap hf) hgb
  have h2 := (stable_convolution_error_tendsto_zero b a C d (gammaCoefficient a) hb ha hC.le
    (stable_gamma_error b B g hbp hg) hmaj).const_mul M
  rw [mul_zero] at h2
  have hi := ((gammaCoefficient_limit (a+b) (add_pos hap hbp)).const_mul (M*N))
  have hh := (h1.add h2).add hi
  have heq : (0+0)+(M*N)*(1/Gamma (a+b)) = A*B*(Gamma a*Gamma b/Gamma (a+b)) := by
    dsimp only [M,N]
    ring
  rw [heq] at hh
  apply hh.congr
  intro n
  change coefficientConvolution e g n / powerTail (a+b-1) n +
    M * (coefficientConvolution d (gammaCoefficient a) n/powerTail (b+a-1) n) +
      M*N*(gammaCoefficient (a+b) n/powerTail (a+b-1) n) =
    coefficientConvolution f g n / powerTail (a+b-1) n
  rw [add_comm b a, coefficientConvolution_comm d, ←gammaCoefficient_convolution a b hap hbp]
  unfold coefficientConvolution
  simp only [e,d,sub_mul,mul_sub,sum_sub_distrib]
  rw [show (∑ j ∈ range (n+1), M*gammaCoefficient a j*g (n-j)) =
      M*(∑ j ∈ range (n+1), gammaCoefficient a j*g (n-j)) by
        simp only [mul_sum,mul_assoc],
    show (∑ j ∈ range (n+1), gammaCoefficient a j*(N*gammaCoefficient b (n-j))) =
      N*(∑ j ∈ range (n+1), gammaCoefficient a j*gammaCoefficient b (n-j)) by
        simp only [mul_sum,mul_left_comm]]
  ring

end WP.V5.FixedGenusConvolution
