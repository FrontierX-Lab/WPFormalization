import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentPaperScale

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseScales
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseM2
open scoped Topology

/-- Actual complexity/genus ratio, h=2g-1. -/
theorem actual_complexity_genus_ratio :
    Tendsto (fun g : ℕ => (complexity g 1 : ℝ)/(g : ℝ)) atTop (𝓝 2) := by
  have hg : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub (hg.const_div_atTop 1)
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hgp
  rw [primitive_complexity g hgp]
  have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
  field_simp

/-- Actual cusp count divided by model center, including the source n-1. -/
theorem actual_cusp_center_ratio (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => (n g : ℝ)/((n g-1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hm : Tendsto (fun g => ((n g-1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_iff.mpr
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop (b+1)] with g hg
    omega
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add (hm.const_div_atTop 1)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hng
  rw [Nat.cast_sub (show 1 ≤ n g by omega),Nat.cast_one]
  have hnR : (2 : ℝ) ≤ n g := by exact_mod_cast hng
  field_simp [show (n g : ℝ)-1 ≠ 0 by linarith]
  ring

/-- The actual epsilon*n/g tends to5/2 from the exact model saddle. -/
theorem actual_epsilon_cusp_genus_ratio (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseEpsilon g (n g)*(n g : ℝ)/(g : ℝ)) atTop (𝓝 (5/2)) := by
  have ht := ((dense_mean_factor_tendsto n hn).mul actual_complexity_genus_ratio).mul (actual_cusp_center_ratio n hn)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hm := exact_saddle_center g (n g) hg hng
  have hmpos : 0 < ((n g-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n g-1 by omega)
  have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
  change (denseEpsilon g (n g)*Psi (primitiveSaddleX g (n g)))*
    ((complexity g 1 : ℝ)/(g : ℝ))*((n g : ℝ)/((n g-1 : ℕ) : ℝ)) = _
  calc
    _ = (denseEpsilon g (n g)*((complexity g 1 : ℝ)*Psi (primitiveSaddleX g (n g))))*
        (n g : ℝ)/((g : ℝ)*((n g-1 : ℕ) : ℝ)) := by ring
    _ = _ := by rw [← hm];field_simp [hmpos.ne',hgne]

/-- Literal first dense-scales component. -/
theorem dense_epsilon_equivalent (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Asymptotics.IsEquivalent atTop (fun g => denseEpsilon g (n g))
      (fun g => 5*(g : ℝ)/(2*(n g : ℝ))) := by
  have ht := (actual_epsilon_cusp_genus_ratio n hn).const_mul (2/5 : ℝ)
  norm_num at ht
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
  have hnne : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
  change (2/5 : ℝ)*(denseEpsilon g (n g)*(n g : ℝ)/(g : ℝ)) = _
  simp only [Pi.div_apply]
  field_simp

#print axioms actual_complexity_genus_ratio
#print axioms actual_cusp_center_ratio
#print axioms actual_epsilon_cusp_genus_ratio
#print axioms dense_epsilon_equivalent
end WP.V5.DenseScales
