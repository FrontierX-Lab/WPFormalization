import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.IntermediateAlgebra

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped _root_.Topology

theorem small_and_intermediate_bottom_rates_proof (P : PsiTheory) :
    ∃ δ₀ C : ℝ,0<δ₀ ∧ δ₀<1 ∧ 0<C ∧ ∃ G : ℕ,
      ∀ g : ℕ,G≤g → 1≤g →
        (∀ k : ℕ,k<3*g-2 → (k:ℝ)≤δ₀*Real.sqrt (g:ℝ) →
          0≤bracketAdjacentRatio P g k-1 ∧
          bracketAdjacentRatio P g k-1≤C*((k:ℝ)+1)/g) ∧
        (∀ k : ℕ,k<3*g-2 → δ₀*Real.sqrt (g:ℝ)≤k →
          (k:ℝ)≤(g:ℝ)^(3/4:ℝ) →
          0≤bracketAdjacentRatio P g k-1 ∧
          bracketAdjacentRatio P g k-1≤C*(Real.log ((g:ℝ)+1)/Real.sqrt (k:ℝ)+
            Real.sqrt ((k:ℝ)/g)+1/(k:ℝ))) := by
  obtain ⟨A,hA,hshort⟩ := bracketAdjacentRatio_short_window P
  obtain ⟨D,hD,Ggap,hgap⟩ := bracketAdjacentRatio_truncated_gap_log_bound P
  obtain ⟨E,hE,Grate,hrate⟩ := bracketAdjacentRatio_small_degree_rate P
  let δ : ℝ := min (1/2) (1/(4*Real.sqrt A))
  let C : ℝ := A+2*Real.sqrt D+1
  have hAs : 0<Real.sqrt A := Real.sqrt_pos.mpr hA
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδlt : δ<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hC : 0<C := by dsimp [C];positivity
  have hCA : A≤C := by dsimp [C];nlinarith [Real.sqrt_nonneg D]
  have hCD : 2*Real.sqrt D≤C := by dsimp [C];linarith
  have hδsqrt : δ*Real.sqrt A≤1/4 := by
    have hh := (le_div_iff₀ (show 0<4*Real.sqrt A by positivity)).mp (min_le_right (1/2:ℝ) (1/(4*Real.sqrt A)))
    change δ*(4*Real.sqrt A)≤1 at hh
    nlinarith
  have hδA : 4*A*δ^2≤1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hδ.le hAs.le) hδsqrt 2
    rw [mul_pow,Real.sq_sqrt hA.le] at hh
    nlinarith
  have htS : Tendsto (fun g : ℕ => Real.sqrt (g:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have htE : Tendsto (fun g : ℕ => E*(g:ℝ)^(-1/8:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul E
  have hevent := (eventually_ge_atTop Ggap).and ((eventually_ge_atTop Grate).and
    ((eventually_ge_atTop 4).and ((htS.eventually_ge_atTop (1/δ)).and
      (htE.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))))))
  obtain ⟨G,hG⟩ := eventually_atTop.mp hevent
  refine ⟨δ,C,hδ,hδlt,hC,G,?_⟩
  intro g hg hg1
  obtain ⟨hggap,hgrate,hg4,hgs,hge⟩ := hG g hg
  have hgR1 : (1:ℝ)≤g := by exact_mod_cast hg1
  have hgRp : (0:ℝ)<g := zero_lt_one.trans_le hgR1
  have hδS : 1≤δ*Real.sqrt (g:ℝ) := by
    have hh := (div_le_iff₀ hδ).mp hgs
    nlinarith only [hh]
  constructor
  · intro k hk hks
    have hw : A*((k:ℝ)+1)^2≤g := by
      have hstep : (k:ℝ)+1≤2*δ*Real.sqrt (g:ℝ) := by linarith
      calc
        _≤A*(2*δ*Real.sqrt (g:ℝ))^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hstep 2) hA.le
        _=(4*A*δ^2)*(g:ℝ) := by rw [mul_pow,mul_pow,Real.sq_sqrt hgRp.le];ring
        _≤_ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδA hgRp.le
    have hh := hshort g hg1 k hk hw
    refine ⟨hh.1,hh.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (by positivity)) hgRp.le
  · intro k hk hks hku
    have hkr : (1:ℝ)≤k := hδS.trans hks
    have hkp : (0:ℝ)<k := zero_lt_one.trans_le hkr
    have hη := sub_nonneg.mpr (bracketAdjacentRatio_ge_one P g k hg1 hk)
    have hηlt : bracketAdjacentRatio P g k-1<1 := (hrate g hgrate k hku).2.trans_lt hge
    have hpow : (g:ℝ)^(3/4:ℝ)≤g := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgR1 (by norm_num : (3/4:ℝ)≤1)
    have hkn : k≤g := by exact_mod_cast hku.trans hpow
    have htwo : 2*(k+1)≤3*g-2 := by omega
    have hh := hgap g hggap hg1 k htwo
    rw [min_eq_left hηlt.le] at hh
    have hL : 0≤Real.log ((g:ℝ)+1) := Real.log_nonneg (by linarith)
    have hb := squared_gap_intermediate_bound D (g:ℝ) (k:ℝ) (Real.log ((g:ℝ)+1))
      (bracketAdjacentRatio P g k-1) hD hgRp hkr hL hh
    refine ⟨hη,hb.trans ?_⟩
    apply mul_le_mul_of_nonneg_right hCD
    exact add_nonneg (add_nonneg (div_nonneg hL (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (div_nonneg (by norm_num) hkp.le)

end WP.V5.CoefficientsVolume.BottomTilt
