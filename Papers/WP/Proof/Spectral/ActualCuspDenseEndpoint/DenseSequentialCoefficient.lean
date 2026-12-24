import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift

/-! Fixed shifts of the actual cusp coefficient law along arbitrary dense
sequences. The genus need not equal the sequence index. No compact upper
bound on n/g is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.RandomGeometry WP.V5.DenseShifts WP.V5.DenseGeometry

lemma sequential_dense_saddle_left (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hgp : ∀ j, 1 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => primitiveSaddleX (gs j) (ns j)) atTop (𝓝[<] xCritical) := by
  have hf := primitive_genus_scale_tendsto_one.comp hg
  have ha : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ) - 1 / (gs j : ℝ))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right _ (-1 : ℝ) hd)
    exact Eventually.of_forall (fun j => by
      have hgR : (1 : ℝ) ≤ gs j := by exact_mod_cast hgp j
      have hi : 1 / (gs j : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hgR
      linarith)
  have ht := hf.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) ha
  have harg : Tendsto (fun j => 2 * ((ns j - 1 : ℕ) : ℝ) /
      (2 * (gs j : ℝ) - 1)) atTop atTop := by
    apply ht.congr'
    exact Eventually.of_forall (fun j => by
      dsimp only [Function.comp_apply]
      rw [primitive_density_shift_identity (gs j) (ns j) (hgp j) (le_trans (by norm_num) (hnp j))]
      ring)
  have hy := Analysis.densityY_tendsto_critical.comp harg
  have hx := XR_continuous.continuousAt.tendsto.comp (hy.mono_right nhdsWithin_le_nhds)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (fun j => (general_planar_saddle_mem _ _ (hgp j) (hnp j)).2)⟩
  simpa only [primitiveSaddleX, Function.comp_def, xCritical] using hx

lemma sequential_fixed_shift_standardized (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hgp : ∀ j, 1 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) (u : ℕ) :
    Tendsto (fun j => (u : ℝ) / standardDeviation (gs j) (ns j)) atTop (𝓝 0) := by
  have hv := epsilon_sq_variance_critical.comp (sequential_dense_saddle_left gs ns hg hgp hnp hd)
  have hev := hv.eventually_const_lt (by norm_num : (1 : ℝ) < 5 / 4)
  have hh := (Analysis.complexity_real_tendsto_atTop 1).comp hg
  have hb := (Real.tendsto_sqrt_atTop.comp hh).const_div_atTop (u : ℝ)
  apply squeeze_zero' _ _ hb
  · exact Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (standardDeviation_pos _ _
      (hgp j) (hnp j)).le)
  · filter_upwards [hev] with j hj
    have hx := general_planar_saddle_mem (gs j) (ns j) (hgp j) (hnp j)
    have he : 0 < denseEpsilon (gs j) (ns j) :=
      sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
    have he1 : denseEpsilon (gs j) (ns j) ≤ 1 := by
      unfold denseEpsilon
      have h0 := div_nonneg hx.1.le Analysis.xCritical_pos_parameter.le
      linarith
    exact (standardized_shift_le _ _ u (u : ℝ) (hgp j) (hnp j) he hj.le
      ((le_div_iff₀ he).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) u]))).2

theorem sequential_fixed_coefficient_ratio (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hgp : ∀ j, 1 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (u : ℕ) (hu : ∀ j, u ≤ ns j - 1) :
    Tendsto (fun j => realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1 - u) /
      realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1)) atTop (𝓝 (xCritical ^ u)) := by
  have hr := shiftedRatio_tendsto_one P gs ns (fun _ => u) hg hn hgp hnp hu
    (sequential_fixed_shift_standardized gs ns hg hgp hnp hd u)
  have hx := (sequential_dense_saddle_left gs ns hg hgp hnp hd).mono_right nhdsWithin_le_nhds
  have ht := hr.mul (hx.pow u)
  simp only [one_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by
    have hp := (general_planar_saddle_mem (gs j) (ns j) (hgp j) (hnp j)).1.ne'
    have hgj := hgp j
    have hnj := hnp j
    have hc : realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1) ≠ 0 := by
      rw [marked_one_realCoeff_volume, Nat.sub_add_cancel (by omega : 1 ≤ ns j)]
      exact (div_pos (diagonal_volume_pos_nonempty P _ _ (by omega)
        (by unfold Stable; omega)) (by positivity)).ne'
    unfold shiftedRatio
    field_simp)

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
