import Papers.WP.Proof.Geometry.NonseparatingFirstMoment.RealCatalog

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
/-- The existing ACTUAL nonseparating MI and volume-ratio bound produce
one threshold before every cusp count and physical length. This is a mean
bound, not the weaker probability bound for the same event. -/
theorem count_lintegral_uniform_upper :
    ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      (∫⁻X : G.Moduli g n (fun _ => 0),primitiveNonseparatingWindowSum T X L
        ∂wpProbability G g n)≤ENNReal.ofReal (Real.exp L*L^2) := by
  obtain ⟨N,hN⟩ := primitive_nonseparating_volume_ratio_bound P
  refine ⟨max 3 N,?_⟩
  intro g hg n L hL
  obtain ⟨hV,hR⟩ := hN g ((le_max_right _ _).trans hg) n
  have hi := primitiveNonseparating_probability_lintegral_upper T MI (g:=g) (n:=n)
    ((le_max_left _ _).trans hg) L hL hV
  apply hi.trans (ENNReal.ofReal_le_ofReal ?_)
  have hh := mul_le_mul_of_nonneg_left hR (mul_nonneg (Real.exp_pos L).le (sq_nonneg L))
  nlinarith

include MI in
lemma count_integrable_and_bound {g n : ℕ} (L : ℝ) (hL : 0≤L)
    (hmean : (∫⁻X : G.Moduli g n (fun _ => 0),primitiveNonseparatingWindowSum T X L
      ∂wpProbability G g n)≤ENNReal.ofReal (Real.exp L*L^2)) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => ((shortFamily T X L).card : ℝ))
      (wpProbability G g n) ∧
    (∫X : G.Moduli g n (fun _ => 0),((shortFamily T X L).card : ℝ) ∂wpProbability G g n)≤Real.exp L*L^2 := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) => primitiveNonseparatingWindowSum T X L) :=
    primitiveNonseparatingWindowSum_measurable T MI L
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have he : (fun X : G.Moduli g n (fun _ => 0) => (primitiveNonseparatingWindowSum T X L).toReal)=
      fun X => ((shortFamily T X L).card : ℝ) := by
    funext X
    exact count_toReal_eq_card T X L hL
  rw [he] at hi
  refine ⟨hi,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean
  have hreal := integral_toReal (μ:=wpProbability G g n) hm.aemeasurable (Eventually.of_forall fun X => by
    rw [primitiveNonseparatingWindowSum_eq_card T X L hL]
    exact ENNReal.natCast_lt_top _)
  rw [←hreal,he,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] at ht
  exact ht

include MI in
/-- Uniform actual signed bounded-test first moment. Integrability is
proved from the actual count mean, rather than supplied as a hypothesis. -/
theorem weighted_mean_uniform_upper :
    ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      ∀f : ℝ→ℝ,Measurable f → ∀C : ℝ,(∀t∈Icc (0 : ℝ) L,|f t|≤C) →
        Integrable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _ => 0),|curveSum T X L f| ∂wpProbability G g n)≤C*(Real.exp L*L^2) := by
  obtain ⟨N,hN⟩ := count_lintegral_uniform_upper T MI
  refine ⟨N,?_⟩
  intro g hg n L hL f hf C hbound
  obtain ⟨hcount,hI⟩ := count_integrable_and_bound T MI L hL (hN g hg n L hL)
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

end WP.V5.Stage1.NonseparatingMean
