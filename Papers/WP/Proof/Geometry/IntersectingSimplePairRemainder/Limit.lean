import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Mean

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.IntersectingPairs
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

include B MI in
/-- Actual full intersecting ordered-pair absolute mean is O(g), from the
proved finite count code and original all-simple first mean. -/
theorem weighted_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    ∃M : ℝ,0<M ∧ ∀ᶠj in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
        weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))) (wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))|
        ∂wpProbability G (gs j) (ns j))≤M*(gs j : ℝ) := by
  obtain ⟨K,N,hN⟩ := weighted_mean_bound H T A AC B MI L hL
  obtain ⟨D,hD,hcount⟩ := diagonalWeightSum_linear_bound H T MI gs ns hg lam hlam hdensity L hL
    (fun _ => (1 : ℝ)) measurable_const 1 (by intro _ _;norm_num)
  simp only [diagonalWeightSum_eq_single,one_mul] at hcount
  let E : ℝ := (K : ℝ)*(C1*C2)
  have hC1 : 0≤C1 := (abs_nonneg (f1 0)).trans (h1 0 ⟨le_rfl,hL⟩)
  have hC2 : 0≤C2 := (abs_nonneg (f2 0)).trans (h2 0 ⟨le_rfl,hL⟩)
  have hE : 0≤E := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC1 hC2)
  refine ⟨E*D+1,add_pos_of_nonneg_of_pos (mul_nonneg hE hD.le) zero_lt_one,?_⟩
  filter_upwards [hg.eventually_ge_atTop N,hcount] with j hj hc
  have hi := hN (gs j) hj (ns j) f1 f2 hf1 hf2 C1 C2 h1 h2
  refine ⟨hi.1,?_⟩
  calc
    _ ≤ E*(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),simpleSum H X L (fun _ => 1) ∂wpProbability G (gs j) (ns j)) := hi.2
    _ ≤ E*(D*(gs j : ℝ)) := mul_le_mul_of_nonneg_left hc.2 hE
    _ = (E*D)*(gs j : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)

include B MI in
theorem weighted_absolute_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨M,_hM,hM⟩ := weighted_linear_bound H T A AC B MI gs ns hg lam hlam hdensity L hL f1 f2 hf1 hf2 C1 C2 h1 h2
  have ht := (tendsto_const_div_atTop_nhds_zero_nat M).comp hg
  apply squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)) ?_ ht
  filter_upwards [hM,hg.eventually_ge_atTop 1] with j hj hgj
  have hpos : 0<(gs j : ℝ) := by exact_mod_cast (show 0<gs j by omega)
  calc
    _ ≤ (M*(gs j : ℝ))/(gs j : ℝ)^2 := div_le_div_of_nonneg_right hj.2 (sq_nonneg _)
    _ = M/(gs j : ℝ) := by field_simp

include B MI in
theorem weighted_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun j => ?_)
    (weighted_absolute_second_scale_zero H T A AC B MI gs ns hg lam hlam hdensity L hL f1 f2 hf1 hf2 C1 C2 h1 h2)
  rw [Real.norm_eq_abs,abs_div]
  have hden : |(gs j : ℝ)^2|=(gs j : ℝ)^2 := abs_of_nonneg (sq_nonneg _)
  rw [hden]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)

end WP.V5.Stage1.IntersectingPairs
