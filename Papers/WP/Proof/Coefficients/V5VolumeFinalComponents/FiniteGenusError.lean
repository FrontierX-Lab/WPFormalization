import Papers.WP.Proof.Volumes.DiagonalFixedGenus
import Papers.WP.Proof.Analysis.ChainProfilePrimitive

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.FinalComponents
open Set Filter WP.Analysis
open scoped Topology

def actualAccumulatedError (P : PsiTheory) (g n : ℕ) : ℝ :=
  Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)-
    ∑ j∈Finset.range n,chainCuspLogProfile ((j:ℝ)/g)

lemma fixed_genus_accumulated_error_tendsto (P : PsiTheory) (g : ℕ) (hg : 1≤g) :
    Tendsto (fun n : ℕ => actualAccumulatedError P g n/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨R,hR,hriemann⟩ := chain_actual_cusp_riemann_sum
  let J : ℕ→ℝ := fun n => ((2*(g:ℝ)+n)/2)*chainProfile ((n:ℝ)/(2*g+n))
  have hscale : Tendsto (fun n : ℕ => (2*(g:ℝ)+n)/(n:ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => 2*(g:ℝ)/(n:ℝ)+1) atTop (𝓝 1) := by
      simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (2*(g:ℝ))).add_const 1
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    rw [add_div,div_self hn0]
  have hmain : Tendsto (fun n : ℕ => (Real.log (normalizedVolume P g n)-J n)/(n:ℝ)) atTop (𝓝 0) := by
    have hh := (diagonal_fixed_genus_error_tendsto P g).mul hscale
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hden : (2*(g:ℝ)+n)≠0 := by positivity
    dsimp only [J]
    field_simp
  have hclosed := tendsto_const_div_atTop_nhds_zero_nat (Real.log (normalizedVolume P g 0))
  have hRzero := tendsto_const_div_atTop_nhds_zero_nat R
  have hrest : Tendsto (fun n : ℕ =>
      ((∑ j∈Finset.range n,chainCuspLogProfile ((j:ℝ)/g))-J n)/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hRzero
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hnp]
    exact div_le_div_of_nonneg_right (hriemann g hg n) hnp.le
  have hh := (hmain.sub hclosed).sub hrest
  simp only [sub_zero] at hh
  convert hh using 1
  funext n
  dsimp only [actualAccumulatedError]
  ring

lemma fixed_genus_accumulated_error_bound (P : PsiTheory) (g : ℕ) (hg : 1≤g) :
    ∃ B : ℝ,0<B ∧ ∀ n : ℕ,|actualAccumulatedError P g n|≤(n:ℝ)*B := by
  have hb := Metric.isBounded_range_of_tendsto _ (fixed_genus_accumulated_error_tendsto P g hg)
  obtain ⟨B,hB,hb⟩ := hb.exists_pos_norm_le
  refine ⟨B,hB,?_⟩
  intro n
  by_cases hn : n=0
  · subst n
    simp [actualAccumulatedError]
  · have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hh := hb (actualAccumulatedError P g n/(n:ℝ)) ⟨n,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hnp] at hh
    have hmul := (div_le_iff₀ hnp).mp hh
    nlinarith only [hmul]

end WP.V5.CoefficientsVolume.FinalComponents
