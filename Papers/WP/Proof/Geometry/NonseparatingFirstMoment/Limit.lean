import Papers.WP.Proof.Geometry.NonseparatingFirstMoment.MeanBounds

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.NonseparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- The actual nonseparating bounded-test contribution is o(g) in absolute
first mean. The all-cusp bound needs no density restriction on the sequence. -/
theorem weighted_absolute_first_mean_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|curveSum T X L f|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := weighted_mean_uniform_upper T MI
  apply squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (C*(Real.exp L*L^2))).comp hg)
  filter_upwards [hg.eventually_ge_atTop N] with j hj
  exact div_le_div_of_nonneg_right (hN (gs j) hj (ns j) L hL f hf C hbound).2 (Nat.cast_nonneg _)

include MI in
/-- The signed actual mean has the same negligible normalization, proved
from the absolute first moment rather than a presumed expectation identity. -/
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

end WP.V5.Stage1.NonseparatingMean
