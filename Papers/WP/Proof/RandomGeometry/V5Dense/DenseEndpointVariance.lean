import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase
import Papers.WP.Proof.HigherOrder.V5CriticalUnitBigO
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle

/-! Actual dense endpoint mean/variance factors at the exact integer saddle.
No endpoint estimate or coefficient shift is a Source field. The critical
analytic units are the existing proved numerical functions. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseShifts
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.HigherOrder.V5
open scoped Topology ENNReal

/-- The genuine critical first-mean unit, independent of GIKM. -/
theorem epsilon_mean_critical :
    Tendsto (fun x : ℝ => (1-x/xCritical)*Psi x) (𝓝[<] xCritical) (𝓝 (5/4)) := by
  obtain ⟨ε,hε,F0,F1,F2,hF0,hF1,hF2,hF00,hF10,htrace⟩ := Analysis.Psi_critical_analytic_factors
  have hunit := critical_unit_pullback Psi F0 1 ε hε
    (fun t ht => by simpa only [Nat.reduceMul] using (htrace t ht).1)
  have ht := hF0.continuousAt.tendsto.comp critical_sqrt_tendsto_zero
  rw [hF00] at ht
  apply ht.congr'
  filter_upwards [hunit] with x hx
  simpa only [Function.comp_apply,pow_one,mul_comm] using hx.2.symm

/-- The genuine variance unit epsilon² Var→5/4. This is not M2. -/
theorem epsilon_sq_variance_critical :
    Tendsto (fun x : ℝ => (1-x/xCritical)^2*euler Psi x)
      (𝓝[<] xCritical) (𝓝 (5/4)) := by
  obtain ⟨ε,hε,F0,F1,F2,hF0,hF1,hF2,hF00,hF10,htrace⟩ := Analysis.Psi_critical_analytic_factors
  have hunit := critical_unit_pullback (euler Psi) F1 2 ε hε
    (fun t ht => by simpa only [Nat.reduceMul] using (htrace t ht).2.1)
  have ht := hF1.continuousAt.tendsto.comp critical_sqrt_tendsto_zero
  rw [hF10] at ht
  apply ht.congr'
  filter_upwards [hunit] with x hx
  simpa only [Function.comp_apply,mul_comm] using hx.2.symm

theorem dense_cusps_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto n atTop atTop := by
  have hr : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
    exact div_le_self (by positivity) hgR
  exact tendsto_natCast_atTop_iff.mp hr

theorem dense_saddle_tendsto_left (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => primitiveSaddleX g (n g)) atTop (𝓝[<] xCritical) := by
  have hnat := dense_cusps_tendsto n hn
  have hlim := primitive_saddle_tendsto_density n (hnat.eventually_ge_atTop 1) ∞
    (ENNReal.tendsto_ofReal_nhds_top.mpr hn)
  simp only [planar_density_saddle_top] at hlim
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hlim,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),hnat.eventually_ge_atTop 2] with g hg hng
  exact (general_planar_saddle_mem g (n g) hg hng).2

/-- Uniform-window growth uses the model center m=n-1, not the exact
mean of the marked coefficient law. -/
theorem exact_saddle_center (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    ((n-1 : ℕ) : ℝ) = (complexity g 1 : ℝ)*Psi (primitiveSaddleX g n) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hh : 0 < 2*(g : ℝ)-1 := by linarith
  have hm : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hs := Analysis.physicalDensitySaddle_spec
    (((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)) (div_pos hm hh)
  have he : XR (densityY (2*(((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)))) = primitiveSaddleX g n := by
    unfold primitiveSaddleX
    congr 2
    ring
  rw [he] at hs
  rw [primitive_complexity g hg,hs.2]
  field_simp

theorem dense_mean_factor_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseEpsilon g (n g)*Psi (primitiveSaddleX g (n g)))
      atTop (𝓝 (5/4)) :=
  epsilon_mean_critical.comp (dense_saddle_tendsto_left n hn)

theorem dense_variance_factor_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseEpsilon g (n g)^2*euler Psi (primitiveSaddleX g (n g)))
      atTop (𝓝 (5/4)) :=
  epsilon_sq_variance_critical.comp (dense_saddle_tendsto_left n hn)

/-- Every fixed C/epsilon shift window lies strictly below the actual
model center eventually, since epsilon*(n-1) diverges like (5/4)h. -/
theorem epsilon_model_center_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseEpsilon g (n g)*((n g-1 : ℕ) : ℝ)) atTop atTop := by
  have hh := Analysis.complexity_real_tendsto_atTop 1
  have ht := (dense_mean_factor_tendsto n hn).pos_mul_atTop (by norm_num : (0 : ℝ) < 5/4) hh
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  rw [exact_saddle_center g (n g) hg hng]
  ring

#print axioms epsilon_mean_critical
#print axioms epsilon_sq_variance_critical
#print axioms dense_cusps_tendsto
#print axioms dense_saddle_tendsto_left
#print axioms exact_saddle_center
#print axioms dense_mean_factor_tendsto
#print axioms dense_variance_factor_tendsto
#print axioms epsilon_model_center_tendsto
end WP.V5.DenseShifts
