import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.CuspEndpoint
import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.CuspEndpoint
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Centering
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairLinearErrors
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Bounded
import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.SignedJacobianSimpleMean

/-! The full original simple two-waist moment in U.1, with all disjoint
incidence graphs, two signed tests, and the actual WP surface throughout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open scoped Classical BigOperators Topology
universe u v w z

namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include MI in
/-- On the original WP probability spaces, the entire signed disjoint
ordered pair moment has the critical product limit. The two-cap star
supplies the entire limit and every other cut has a controlled contribution. -/
theorem original_dense_simple_disjoint_wp_product (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (Cf Cq : ℝ) (hfB : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ Cf)
    (hqB : ∀ t ∈ Icc (0 : ℝ) L, |q t| ≤ Cq) :
    let F (R : Fin 2 → ℝ) := f (R 0)*q (R 1)
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      selectedSum H X L (Disjoint H T) F) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      selectedSum H X L (Disjoint H T) F ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2)
      atTop (𝓝 ((∫ t in Icc 0 L, f t*t*criticalPlanarDensity P G t)*
        (∫ t in Icc 0 L, q t*t*criticalPlanarDensity P G t))) := by
  dsimp only
  let F (R : Fin 2 → ℝ) := f (R 0)*q (R 1)
  let w : Fin 2 → ℝ → ℝ := ![f,q]
  let C : Fin 2 → ℝ := ![Cf,Cq]
  have hw : ∀ i, Measurable (w i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hq
  have hC : ∀ i, ∀ t ∈ Icc (0 : ℝ) L, |w i t| ≤ C i := by
    intro i
    fin_cases i
    · exact hfB
    · exact hqB
  have hLead := WP.V5.Stage1.TwoPlanarCaps.original_dense_two_cap_product_wp_moment H T MI gs ns
    hg hd L hL w hw C hC
  change (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L F) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L F ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2)
      atTop (𝓝 ((∫ t in Icc 0 L, f t*t*criticalPlanarDensity P G t)*
        (∫ t in Icc 0 L, q t*t*criticalPlanarDensity P G t))) at hLead
  have hF : Measurable F :=
    (hf.comp (measurable_pi_apply 0)).mul (hq.comp (measurable_pi_apply 1))
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hfB 0 ⟨le_rfl,hL⟩)
  have hFbox (R : Fin 2 → ℝ) (hR : ∀ i, R i ∈ Icc (0 : ℝ) L) : |F R| ≤ Cf*Cq := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hfB _ (hR 0)) (hqB _ (hR 1)) (abs_nonneg _) hCf
  obtain ⟨K,_,hRem⟩ := WP.V5.Stage1.OtherDisjointPairs.original_nonstar_two_edge_wp_endpoint_bound
    T MI gs ns hg hd L hL F hF (Cf*Cq) hFbox
  have hRemLimit : Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L F
      ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat K).comp hg)
    filter_upwards [hRem] with j hj
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (ns j : ℝ))]
    exact (div_le_div_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)).trans hj.2
  have hBoth := ((hg.eventually_ge_atTop 1).and hLead.1).and hRem
  refine ⟨?_,?_⟩
  · filter_upwards [hBoth] with j hj
    simp_rw [WP.V5.Stage1.SimpleTruncatedMoments.disjoint_split H T hj.1.1 _ L]
    exact hj.1.2.add hj.2.1
  · have ht := hLead.2.add hRemLimit
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hBoth] with j hj
    rw [←add_div,←integral_add hj.1.2 hj.2.1]
    apply congrArg (fun x : ℝ => x/(ns j : ℝ)^2)
    apply integral_congr_ae
    exact Eventually.of_forall fun X =>
      (WP.V5.Stage1.SimpleTruncatedMoments.disjoint_split H T hj.1.1 X L F).symm

include B MI in
/-- Adding coincident and intersecting pairs to the same signed disjoint
WP moment gives the original full mixed second moment. Their original
absolute expectations are O(n), so they vanish at n² scale. -/
theorem original_dense_simple_wp_mixed_second_moment (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (Cf Cq : ℝ) (hfB : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ Cf)
    (hqB : ∀ t ∈ Icc (0 : ℝ) L, |q t| ≤ Cq) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X L f * simpleSum H X L q) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      simpleSum H X L f * simpleSum H X L q ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2)
      atTop (𝓝 ((∫ t in Icc 0 L, f t*t*criticalPlanarDensity P G t)*
        (∫ t in Icc 0 L, q t*t*criticalPlanarDensity P G t))) := by
  let F (R : Fin 2 → ℝ) := f (R 0)*q (R 1)
  let D {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) := diagonalWeightSum H X L f q
  let S {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) := selectedSum H X L (Disjoint H T) F
  let I {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :=
    WP.V5.Stage1.IntersectingPairs.weightedSum H T X L F
  have he {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      simpleSum H X L f*simpleSum H X L q = D X+S X+I X := by
    have h := pairSum_eq_three H T X L F
    unfold F at h
    rw [pairSum_product] at h
    exact h
  have hS := original_dense_simple_disjoint_wp_product H T MI gs ns hg hd L hL f q hf hq Cf Cq hfB hqB
  obtain ⟨K,_,hPair⟩ := actual_simple_dense_pair_errors_linear H T MI A AC B gs ns hg hd L hL
  have hTail := hPair.mono (fun _ h => h f q hf hq Cf Cq hfB hqB)
  have hn := cusps_tendsto gs ns hg hd
  have hnR : Tendsto (fun j => (ns j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hz : Tendsto (fun j => (K*(Cf*Cq))/ (ns j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (K*(Cf*Cq)) |>.comp hn
  have hD : Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      D X ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hz
    filter_upwards [hTail,hnR.eventually_gt_atTop 0] with j hj hnj
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (ns j : ℝ))]
    calc
      _ ≤ (K*(Cf*Cq)*(ns j : ℝ))/(ns j : ℝ)^2 :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hj.2.2.2) (sq_nonneg _)
      _ = _ := by field_simp
  have hI : Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      I X ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hz
    filter_upwards [hTail,hnR.eventually_gt_atTop 0] with j hj hnj
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (ns j : ℝ))]
    calc
      _ ≤ (K*(Cf*Cq)*(ns j : ℝ))/(ns j : ℝ)^2 :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hj.2.2.1) (sq_nonneg _)
      _ = _ := by field_simp
  refine ⟨?_,?_⟩
  · filter_upwards [hTail,hS.1] with j hj hs
    simp_rw [he]
    exact (hj.2.1.add hs).add hj.1
  · have ht := (hD.add hS.2).add hI
    simp only [zero_add,add_zero] at ht
    apply ht.congr'
    filter_upwards [hTail,hS.1] with j hj hs
    have hDS := integral_add hj.2.1 hs
    have hDSI := integral_add (hj.2.1.add hs) hj.1
    simp only [Pi.add_apply] at hDS hDSI
    rw [←add_div,←add_div,←hDS,←hDSI]
    apply congrArg (fun x : ℝ => x/(ns j : ℝ)^2)
    apply integral_congr_ae
    exact Eventually.of_forall fun X => (he X).symm

include MI in
/-- Actual simple cut intensities for q=1 and q=2 factor on the same
parent WP measure. The first moments include their connected and every
separating topology, and the paired term includes every disjoint topology. -/
theorem original_dense_simple_disjoint_wp_factorization (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (Cf Cq : ℝ) (hfB : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ Cf)
    (hqB : ∀ t ∈ Icc (0 : ℝ) L, |q t| ≤ Cq) :
    Tendsto (fun j =>
      ((∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        selectedSum H X L (Disjoint H T) (fun R => f (R 0)*q (R 1))
          ∂wpProbability G (gs j) (ns j)) -
        (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X L f
            ∂wpProbability G (gs j) (ns j)) *
          (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X L q
            ∂wpProbability G (gs j) (ns j))) / (ns j : ℝ)^2) atTop (𝓝 0) := by
  have hn := cusps_tendsto gs ns hg hd
  have hz := inverse_density_tendsto_zero gs ns hd
  have hg₂ := hg.eventually_ge_atTop 2
  have h₁ := WP.V5.Stage1.RegularizedHeat.CuspDenseComplex.theta_zero_signed_simple_mean H T MI
    gs ns hg₂ hn hz L hL f hf (bounded_weight_jacobian_integrable L hL f hf Cf hfB)
  have h₂ := WP.V5.Stage1.RegularizedHeat.CuspDenseComplex.theta_zero_signed_simple_mean H T MI
    gs ns hg₂ hn hz L hL q hq (bounded_weight_jacobian_integrable L hL q hq Cq hqB)
  have hpair := original_dense_simple_disjoint_wp_product H T MI gs ns hg hd L hL f q hf hq Cf Cq hfB hqB
  have ht := hpair.2.sub (h₁.2.mul h₂.2)
  simp only [sub_self] at ht
  simpa only [div_mul_div_comm, ←pow_two, ←sub_div] using ht

include B MI in
/-- The simple statistic has zero centered second moment in the limit,
on the original cusp-dominated WP probability spaces. A positive short
waist cutoff gives exactly the bounded test used in Appendix U. -/
theorem original_dense_simple_wp_mean_square_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun j => ∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (simpleSum H X L f/(ns j : ℝ) -
        ∫ t in Icc 0 L, f t*t*criticalPlanarDensity P G t)^2
      ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  let m := ∫ t in Icc 0 L, f t*t*criticalPlanarDensity P G t
  let S (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := simpleSum H X L f/(ns j : ℝ)
  have hn := cusps_tendsto gs ns hg hd
  have h₁ := WP.V5.Stage1.RegularizedHeat.CuspDenseComplex.theta_zero_signed_simple_mean H T MI
    gs ns (hg.eventually_ge_atTop 2) hn (inverse_density_tendsto_zero gs ns hd)
    L hL f hf (bounded_weight_jacobian_integrable L hL f hf C hbound)
  have h₂ := original_dense_simple_wp_mixed_second_moment H T MI A AC B gs ns hg hd
    L hL f f hf hf C C hbound hbound
  have ht₁ : Tendsto (fun j => ∫ X, S j X ∂wpProbability G (gs j) (ns j)) atTop (𝓝 m) := by
    simpa only [S,integral_div] using h₁.2
  have hSq (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :
      (S j X)^2 = simpleSum H X L f * simpleSum H X L f / (ns j : ℝ)^2 := by
    simp only [S,div_pow,pow_two (simpleSum H X L f)]
  have ht₂ : Tendsto (fun j => ∫ X, (S j X)^2 ∂wpProbability G (gs j) (ns j)) atTop (𝓝 (m*m)) := by
    simp_rw [hSq,integral_div]
    exact h₂.2
  have ht := (ht₂.sub (ht₁.const_mul (2*m))).add_const (m^2)
  rw [show m*m-2*m*m+m^2=0 by ring] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1,h₁.1,h₂.1]
    with j hgj hnj hj₁ hj₂
  let : IsProbabilityMeasure (wpProbability G (gs j) (ns j)) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G (gs j) (ns j) (by unfold WP.Stable; omega) hnj
  have hs : Integrable (S j) (wpProbability G (gs j) (ns j)) := hj₁.div_const _
  have hs2 : Integrable (fun X => (S j X)^2) (wpProbability G (gs j) (ns j)) := by
    simp_rw [hSq]
    exact hj₂.div_const ((ns j : ℝ)^2)
  exact (WP.V5.Stage1.SimpleTruncatedMoments.centered_square_integrable_and_integral
    (wpProbability G (gs j) (ns j)) (S j) m hs hs2).2.symm

end WP.V5.DenseSimple
