import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnLaw

/-! At any fixed positive fraction of the label scale, the simultaneous
exception has vanishing relative mass in the size window. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem repeatPrice_tendsto {K : ℕ} (hk : 0 < K) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * repeatPrice N (N / K : ℕ) (N / K : ℕ))
      atTop (𝓝 0) := by
  have hd : Tendsto (fun N : ℕ => N / K) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k * K)] with N hN
    exact (Nat.le_div_iff_mul_le hk).mpr hN
  have ht : Tendsto (fun N : ℕ => ((N / K : ℕ) : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun N : ℕ => ((N / K : ℕ) : ℝ)) ?_
      (tendsto_natCast_atTop_atTop.comp hd)
    intro n
    simp
  have hs : Tendsto (fun N : ℕ => spineFactor (1 / 16) (N / K : ℕ)) atTop (𝓝 0) := by
    simpa only [spineFactor, Int.cast_natCast, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp ht
  have h := hs.const_mul (32 * steepConstant * (2 * (K : ℝ)) ^ 6)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (sq_nonneg _) (repeatPrice_nonneg _ _ _)) ?_ h
  filter_upwards [hd.eventually (eventually_ge_atTop 1)] with N hN
  change 1 ≤ N / K at hN
  refine repeatPrice_scaled N (by omega) ?_
  have hm := Nat.mul_le_mul_left K hN
  have hu : N ≤ 2 * K * (N / K) := by
    rw [Nat.mul_assoc]
    have := Nat.mod_add_div N K
    have := Nat.mod_lt N hk
    omega
  exact_mod_cast hu

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
