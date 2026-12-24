import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.MeanBounds

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositiveSeparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Two-positive-genus curves have absolute first mean tending to zero,
with the explicit O(g^-1) bound supplied by the preceding theorem. -/
theorem weighted_absolute_first_mean_tendsto_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|curveSum T X L f|
        ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  obtain ⟨K,_hK,N,hN⟩ := weighted_mean_uniform_inverse_genus T MI
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (C*(Real.exp L*(L^2/2)*K))).comp hg)
  filter_upwards [hg.eventually_ge_atTop N] with j hj
  dsimp only [Function.comp_def]
  convert (hN (gs j) hj (ns j) L hL f hf C hbound).2 using 1
  ring

include MI in
theorem weighted_absolute_first_mean_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|curveSum T X L f|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop (𝓝 0) := by
  have ht := (weighted_absolute_first_mean_tendsto_zero T MI gs ns hg L hL f hf C hbound).mul
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hg)
  simpa only [Function.comp_def,mul_one_div,zero_mul] using ht

include MI in
theorem weighted_first_mean_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),curveSum T X L f
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun j => ?_)
    (weighted_absolute_first_mean_zero T MI gs ns hg L hL f hf C hbound)
  rw [Real.norm_eq_abs,abs_div]
  have hden : |(gs j : ℝ)|=(gs j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hden]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (Nat.cast_nonneg _)

end WP.V5.Stage1.PositiveSeparatingMean
