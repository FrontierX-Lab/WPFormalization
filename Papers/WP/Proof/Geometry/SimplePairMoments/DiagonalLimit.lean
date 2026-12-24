import Papers.WP.Proof.Geometry.SimplePairMoments.Diagonal

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

lemma product_test_bound (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (C1 C2 : ℝ)
    (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    ∀t∈Icc (0 : ℝ) L,|f1 t*f2 t|≤C1*C2 := by
  have hC1 : 0≤C1 := (abs_nonneg (f1 0)).trans (h1 0 ⟨le_rfl,hL⟩)
  intro t ht
  rw [abs_mul]
  exact mul_le_mul (h1 t ht) (h2 t ht) (abs_nonneg _) hC1

include T MI in
/-- Actual diagonal integrability is derived from the completed one-edge
MI first mean; it is not supplied as a new assumption. -/
theorem diagonalWeightSum_eventually_integrable (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    ∀ᶠj in atTop,Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      diagonalWeightSum H X L f1 f2) (wpProbability G (gs j) (ns j)) := by
  obtain ⟨N,hN⟩ := simpleSum_integrable_and_mean H T MI
  filter_upwards [hg.eventually_ge_atTop N] with j hj
  simpa only [diagonalWeightSum_eq_single] using
    (hN (gs j) hj (ns j) L hL (fun t => f1 t*f2 t) (hf1.mul hf2) (C1*C2)
      (product_test_bound L hL f1 f2 C1 C2 h1 h2)).1

include T MI in
/-- The diagonal ordered-pair contribution has its actual order-g first
coefficient, obtained by a literal pair/single-curve identity. -/
theorem diagonalWeightSum_first_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),diagonalWeightSum H X L f1 f2
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop
      (𝓝 (∫t in Icc 0 L,(f1 t*f2 t)*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t)) := by
  simpa only [diagonalWeightSum_eq_single] using all_simple_weighted_first_mean H T MI gs ns hg
    lam hlam hdensity L hL (fun t => f1 t*f2 t) (hf1.mul hf2) (C1*C2) (product_test_bound L hL f1 f2 C1 C2 h1 h2)

include T MI in
/-- Source diagonal O(g), for the actual nonnegative squared weight. -/
theorem diagonalWeightSum_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    ∃M : ℝ,0<M ∧ ∀ᶠj in atTop,
      0≤(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),diagonalWeightSum H X L f f
        ∂wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),diagonalWeightSum H X L f f
        ∂wpProbability G (gs j) (ns j))≤M*(gs j : ℝ) := by
  let a := ∫t in Icc 0 L,(f t*f t)*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t
  let M := max 1 |a|+1
  have hM : 0<M := by dsimp [M];have hh := le_max_left (1 : ℝ) |a|;linarith
  have ha : a<M := by dsimp [M];have h1 := le_abs_self a;have h2 := le_max_right (1 : ℝ) |a|;linarith
  have ht := diagonalWeightSum_first_mean H T MI gs ns hg lam hlam hdensity L hL f f hf hf C C hbound hbound
  have hb := ht.eventually (eventually_lt_nhds ha)
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,hg.eventually_ge_atTop 1] with j hj hgj
  refine ⟨integral_nonneg (fun X => diagonalWeightSum_self_nonneg H X L f),?_⟩
  exact (div_le_iff₀ (show 0<(gs j : ℝ) by exact_mod_cast (show 0<gs j by omega))).mp hj.le

include T MI in
/-- The actual ordered-pair diagonal is negligible at the g^2 second-
moment scale. No off-diagonal moment or variance premise is used. -/
theorem diagonalWeightSum_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f1 f2 : ℝ→ℝ) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (C1 C2 : ℝ) (h1 : ∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) (h2 : ∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),diagonalWeightSum H X L f1 f2
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  have ht := (diagonalWeightSum_first_mean H T MI gs ns hg lam hlam hdensity L hL
    f1 f2 hf1 hf2 C1 C2 h1 h2).mul ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hg)
  simp only [mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun j => by
    simp only [Function.comp_def,div_mul_div_comm,mul_one,pow_two]

end WP.V5.Stage1.SimplePairs
