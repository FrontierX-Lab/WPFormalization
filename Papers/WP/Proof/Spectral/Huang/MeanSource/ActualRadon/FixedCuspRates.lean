import Papers.WP.Proof.Spectral.Huang.Mean.SequenceTraceLossRates

/-! Fixed-cusp rates for the cutoff and polynomial trace remainder. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.NormalSourceMean

open DetectorProof CriticalMeanProof Filter Real
open scoped _root_.Topology

theorem fixed_cusp_scaled_error (σ : ℝ) (hσ : 0 < σ)
    (C D n : ℕ) (hSmall : 3 * σ * D < 1) :
    Tendsto (fun g : ℕ => (g : ℝ) * criticalPolynomialError C D g n (huangPowerDegree σ g))
      atTop (𝓝 0) := by
  let K : ℝ := 2 * (n + 1 : ℝ)^3 * (3*C : ℝ)^(3*D)
  have hExp : 0 < 1 - 3*σ*D := by linarith
  have hRpow : Tendsto (fun g : ℕ => (g : ℝ)^(3*σ*D-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hExp).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
    convert h using 1
    funext g
    congr 1
    ring
  have hHalf := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp
    (huangPowerDegree_tendsto σ hσ)
  have hLim := (hRpow.const_mul K).add (hHalf.const_mul ((n+1:ℝ)^2))
  simp only [mul_zero,add_zero] at hLim
  apply squeeze_zero' (Eventually.of_forall (fun g => by unfold criticalPolynomialError; positivity)) _ hLim
  filter_upwards [eventually_ge_atTop 1] with g hg
  let Q := huangPowerDegree σ g
  have hg₀ : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hQ : (Q:ℝ)^(3*D) ≤ (g:ℝ)^(3*σ*D) := by
    calc
      _ ≤ ((g:ℝ)^σ)^(3*D) := pow_le_pow_left₀ (by positivity) (huangPowerDegree_upper σ g) _
      _ = _ := by rw [← rpow_mul_natCast hg₀.le]; congr 1; push_cast; ring
  have hFactor : ((((3*C*Q : ℕ):ℝ)^D)^3) =
      (3*C : ℝ)^(3*D)*(Q:ℝ)^(3*D) := by push_cast; rw [← pow_mul, Nat.mul_comm D, mul_pow]
  change (g:ℝ) * criticalPolynomialError C D g n Q ≤
    K*(g:ℝ)^(3*σ*D-1)+(n+1:ℝ)^2*(1/2:ℝ)^Q
  rw [criticalPolynomialError,hFactor]
  have he : (g:ℝ)^(3*σ*D-1) = (g:ℝ)^(3*σ*D)/g := by rw [Real.rpow_sub hg₀, Real.rpow_one]
  rw [he]
  calc
    _ = K*(Q:ℝ)^(3*D)/(g:ℝ)+(n+1:ℝ)^2*(1/2:ℝ)^Q := by dsimp [K]; field_simp [hg₀.ne']
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

theorem fixed_cusp_scaled_cutoff (L : ℝ) (hL : 0 < L) (n : ℕ) (Q : ℕ → ℕ)
    (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun g : ℕ => (g:ℝ)*((n:ℝ)/(surfaceArea g n*truncationHeight L (Q g))))
      atTop (𝓝 0) := by
  have hQR : Tendsto (fun g => (Q g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hQ
  have hY : Tendsto (fun g => truncationHeight L (Q g)) atTop atTop := by
    exact (tendsto_exp_atTop.comp (hQR.const_mul_atTop hL)).const_mul_atTop (by norm_num)
  have hInv := (tendsto_inv_atTop_zero.comp hY).const_mul (n:ℝ)
  simp only [mul_zero] at hInv
  apply squeeze_zero' _ _ hInv
  · filter_upwards [eventually_ge_atTop 3] with g hg
    have hA := surfaceArea_pos g n hg
    unfold truncationHeight
    positivity
  · filter_upwards [eventually_ge_atTop 3] with g hg
    have hg₀ : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hg₃ : (3:ℝ) ≤ g := by exact_mod_cast hg
    have hA : (g:ℝ) ≤ surfaceArea g n := by
      unfold surfaceArea
      calc
        _ ≤ 2*Real.pi*(g:ℝ) := le_mul_of_one_le_left hg₀.le (by linarith [Real.pi_gt_three])
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
    have hPos : 0 < truncationHeight L (Q g) := by unfold truncationHeight; positivity
    have hDen : (g:ℝ)*truncationHeight L (Q g) ≤ surfaceArea g n*truncationHeight L (Q g) :=
      mul_le_mul_of_nonneg_right hA hPos.le
    change (g:ℝ)*((n:ℝ)/(surfaceArea g n*truncationHeight L (Q g))) ≤
      (n:ℝ)*(truncationHeight L (Q g))⁻¹
    calc
      _ ≤ (g:ℝ)*((n:ℝ)/((g:ℝ)*truncationHeight L (Q g))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (mul_pos hg₀ hPos) hDen) hg₀.le
      _ = _ := by field_simp [hg₀.ne',hPos.ne']

end WP.V5.Spectral.NormalSourceMean
