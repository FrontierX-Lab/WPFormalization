import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.RealCatalog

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
/-- The genuine actual count mean, retaining the source O(g^-1) rate
uniformly in every cusp count and physical cutoff. -/
theorem count_lintegral_uniform_inverse_genus :
    ∃K : ℝ,0<K ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      (∫⁻X : G.Moduli g n (fun _ => 0),primitiveSeparatingWindowSum T X L
        ∂wpProbability G g n)≤ENNReal.ofReal (Real.exp L*(L^2/2)*K/(g : ℝ)) := by
  obtain ⟨K,hK,N,hN⟩ := primitive_separating_volume_sum_uniform P
  obtain ⟨M,hM⟩ := primitive_nonseparating_volume_ratio_bound P
  refine ⟨K,hK,max 3 (max N M),?_⟩
  intro g hg n L hL
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  have hgN : N≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgM : M≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hi := primitiveSeparating_probability_lintegral_upper T MI (g:=g) (n:=n) hg3 L hL (hM g hgM n).1
  apply hi.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold primitiveSeparatingWindowEnvelope
  convert mul_le_mul_of_nonneg_left (hN g hgN n)
    (show 0≤Real.exp L*(L^2/2) by positivity) using 1
  ring

include MI in
lemma count_integrable_and_bound {g n : ℕ} (L B : ℝ) (hB : 0≤B)
    (hmean : (∫⁻X : G.Moduli g n (fun _ => 0),primitiveSeparatingWindowSum T X L
      ∂wpProbability G g n)≤ENNReal.ofReal B) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => ((shortFamily T X L).card : ℝ))
      (wpProbability G g n) ∧
    (∫X : G.Moduli g n (fun _ => 0),((shortFamily T X L).card : ℝ) ∂wpProbability G g n)≤B := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) => primitiveSeparatingWindowSum T X L) :=
    primitiveSeparatingWindowSum_measurable T MI L
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have he : (fun X : G.Moduli g n (fun _ => 0) => (primitiveSeparatingWindowSum T X L).toReal)=
      fun X => ((shortFamily T X L).card : ℝ) := by
    funext X
    exact count_toReal_eq_card T X L
  rw [he] at hi
  refine ⟨hi,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean
  have hreal := integral_toReal (μ:=wpProbability G g n) hm.aemeasurable (Eventually.of_forall fun X => by
    rw [←curveSum_one_eq_count T X L]
    simp only [curveSum,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.natCast_lt_top _)
  rw [←hreal,he,ENNReal.toReal_ofReal hB] at ht
  exact ht

include MI in
/-- Derived integrability and the actual bounded signed-test absolute mean.
The paper's original inverse-genus bound is kept; it is not a new input. -/
theorem weighted_mean_uniform_inverse_genus :
    ∃K : ℝ,0<K ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      ∀f : ℝ→ℝ,Measurable f → ∀C : ℝ,(∀t∈Icc (0 : ℝ) L,|f t|≤C) →
        Integrable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _ => 0),|curveSum T X L f| ∂wpProbability G g n)≤
          C*(Real.exp L*(L^2/2)*K/(g : ℝ)) := by
  obtain ⟨K,hK,N,hN⟩ := count_lintegral_uniform_inverse_genus T MI
  refine ⟨K,hK,N,?_⟩
  intro g hg n L hL f hf C hbound
  obtain ⟨hcount,hI⟩ := count_integrable_and_bound T MI L _ (by positivity) (hN g hg n L hL)
  have hC : 0≤C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hsum : Integrable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) (wpProbability G g n) := by
    apply Integrable.mono' (hcount.const_mul C) (curveSum_real_measurable T MI L f hf).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]
      exact curveSum_norm_bound T X L f C hbound
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∫X : G.Moduli g n (fun _ => 0),C*((shortFamily T X L).card : ℝ) ∂wpProbability G g n :=
      integral_mono hsum.abs (hcount.const_mul C) (fun X => curveSum_norm_bound T X L f C hbound)
    _ = C*(∫X : G.Moduli g n (fun _ => 0),((shortFamily T X L).card : ℝ) ∂wpProbability G g n) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hI hC

end WP.V5.Stage1.PositiveSeparatingMean
