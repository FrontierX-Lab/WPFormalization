import Papers.WP.Proof.HigherOrder.V5FixedCentralDeformation
import Papers.WP.Proof.Analysis.LogarithmicGaussianCutoff
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

lemma central_fixed_order_cutoff_window (A c C:ℝ) (hA:0 < A) (hc:0 < c) (hC:0 < C) :
    ∃ H:ℝ, 1 < H ∧ ∀ h:ℝ, H ≤ h → ∀ M:ℝ, Real.rpow h (1/4:ℝ) ≤ M →
      let R:=c*Real.sqrt M
      let T:=Real.sqrt (A*Real.log h)
      1 ≤ R ∧ 0 < T ∧ 16*T < R ∧ T^2=A*Real.log h ∧
        ∀ t:ℝ, |t| ≤ T → 2 ≤ fixedCentralRadius R C t := by
  let D:ℝ := 32*(C+1)*(1+A)^2
  let epsilon:ℝ := c/D
  have hD:0 < D := by dsimp [D];positivity
  have heps:0 < epsilon := div_pos hc hD
  have hlittle := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num:(0:ℝ)<1/8)).bound heps
  have hevent:∀ᶠ h:ℝ in atTop,
      1 < h ∧ 1 ≤ Real.log h ∧ D*(Real.log h)^2 ≤ c*Real.rpow h (1/8:ℝ) := by
    filter_upwards [hlittle,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with h hl hh hlog
    have hhp:0 < h := lt_trans zero_lt_one hh
    have he:(Real.log h)^(2:ℝ)=(Real.log h)^2 := Real.rpow_natCast _ 2
    have hl':(Real.log h)^2 ≤ epsilon*Real.rpow h (1/8:ℝ) := by
      simpa only [he,Real.norm_eq_abs,Real.rpow_eq_pow,abs_of_nonneg (sq_nonneg (Real.log h)),abs_of_nonneg (Real.rpow_nonneg hhp.le (1/8:ℝ))] using hl
    refine ⟨hh,hlog,?_⟩
    have hb := mul_le_mul_of_nonneg_left hl' hD.le
    have hcancel:D*epsilon=c := by dsimp [epsilon];field_simp
    simpa only [←mul_assoc,hcancel] using hb
  obtain ⟨H0,hH0⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨max H0 2,by exact lt_of_lt_of_le (by norm_num:(1:ℝ)<2) (le_max_right _ _),?_⟩
  intro h hh M hM
  obtain ⟨hh1,hlog,hsize⟩ := hH0 h ((le_max_left _ _).trans hh)
  have hhp:0 < h := lt_trans zero_lt_one hh1
  have hMp:0 < M := (Real.rpow_pos_of_pos hhp _).trans_le hM
  let T:ℝ := Real.sqrt (A*Real.log h)
  let R:ℝ := c*Real.sqrt M
  have hroot:Real.rpow h (1/8:ℝ) ≤ Real.sqrt M := by
    have he:Real.sqrt (Real.rpow h (1/4:ℝ))=Real.rpow h (1/8:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_eq_pow,←Real.rpow_mul hhp.le]
      norm_num
    rw [←he]
    exact Real.sqrt_le_sqrt hM
  have hRbudget:D*(Real.log h)^2 ≤ R := hsize.trans (mul_le_mul_of_nonneg_left hroot hc.le)
  have hT:0 < T := Real.sqrt_pos.mpr (mul_pos hA (by linarith))
  have hT2:T^2=A*Real.log h := Real.sq_sqrt (by positivity)
  have hq:(1+T^2)^2 ≤ (1+A)^2*(Real.log h)^2 := by
    have hb:1+T^2 ≤ (1+A)*Real.log h := by rw [hT2];nlinarith
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (mul_pow _ _ _)
  have hfund:32*(C+1)*(1+T^2)^2 ≤ R := by
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (by simpa only [D,mul_assoc] using hRbudget)
  have hq1:1 ≤ (1+T^2)^2 := one_le_pow₀ (by nlinarith [sq_nonneg T])
  have hRone:1 ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hq1 (by positivity:(0:ℝ)≤32*(C+1))]
  refine ⟨hRone,hT,?_,hT2,?_⟩
  · have htq:T ≤ (1+T^2)^2 := by simpa only [abs_of_pos hT] using (real_cubic_weight_bound T).1
    nlinarith [mul_pos hC (show 0 < (1+T^2)^2 by positivity)]
  · intro t ht
    change |t| ≤ T at ht
    have ht2:t^2 ≤ T^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    have hqt:(1+t^2)^2 ≤ (1+T^2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hden:0 < 16*(C+1)*(1+t^2)^2 := by positivity
    apply (le_div_iff₀ hden).mpr
    have hb := (mul_le_mul_of_nonneg_left hqt (by positivity:(0:ℝ)≤32*(C+1))).trans hfund
    nlinarith only [hb]
end WP.HigherOrder.V5
