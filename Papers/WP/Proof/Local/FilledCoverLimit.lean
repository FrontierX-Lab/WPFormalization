import Papers.WP.Proof.Local.FilledCoverLaws
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

/-! On any fixed observed ball, pass uniform cutoff estimates through total
variation. The radius may depend on the requested energy and error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology UpperHalfPlane
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Statements
open WP.V5.Local.QuotientClassBorel WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.External WP.External.HyperbolicPacking

namespace WP.V5.Spectral.PlanarCutoffs
open SphereNet
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof

theorem rate_vanishes : Tendsto resistanceFailureRate atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 3 by norm_num)).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold resistanceFailureRate
  rw [neg_div, Real.rpow_neg hx.le, div_eq_mul_inv, mul_comm]

/-- A one-sided event bound passes from the finite balls to the limit law. -/
theorem bound_of_ball_tv (μ : ℕ → Measure ProperGHP) (ν : Measure ProperGHP)
    [∀ k, IsProbabilityMeasure (μ k)] [IsProbabilityMeasure ν] (r : ℝ≥0)
    (h : Tendsto (fun k => totalVariationDistance ((μ k).map (fun x => measuredBall x r))
      (ν.map (fun x => measuredBall x r))) atTop (𝓝 0)) (D : Set CompactGHP)
    (hD : MeasurableSet D) (b : ℝ≥0∞)
    (hb : ∀ k, μ k ((fun x => measuredBall x r) ⁻¹' D) ≤ b) :
    ν ((fun x => measuredBall x r) ⁻¹' D) ≤ b := by
  let f := fun x => measuredBall x r
  have hf : Measurable f := measurable_properClosedBall r
  rw [← Measure.map_apply hf hD]
  by_cases ht : b = ⊤
  · rw [ht]
    exact le_top
  have h' (k : ℕ) : ((ν.map f) D).toReal ≤
      b.toReal + totalVariationDistance ((μ k).map f) (ν.map f) := by
    have h₁ := event_le_totalVariationDistance ((μ k).map f) (ν.map f) D hD
    have h₂ : (((μ k).map f) D).toReal ≤ b.toReal :=
      ENNReal.toReal_mono ht (by rw [Measure.map_apply hf hD]; exact hb k)
    linarith [(abs_le.mp h₁).1]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
  have hh := ge_of_tendsto' (tendsto_const_nhds.add h) h'
  rwa [add_zero] at hh

def HasArbitrarilySmallCovers (δ : ℝ) (x : ProperGHP) : Prop :=
  ∀ i : ℕ, ∃ (r : ℝ≥0) (R E : ℝ), R + 1 ≤ (r : ℝ) ∧
    E < 1 / ((i : ℝ) + 1) ∧ measuredBall x r ∈ goodBall δ R E ∩ smallVolumeWindow δ

/-- The same plateau radius works for all energies. We never choose a
measurable family of centers, support sets, or smooth functions. -/
theorem ae_small_covers (ν : Measure ProperGHP) {δ c B : ℝ} (hc : 0 < c)
    (hdom : ∀ τ : ℝ, 0 ≤ τ → ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 < u → 24 ≤ c * Real.log u →
      ∀ r : ℝ≥0, ν (coverFailure δ ((8 * (c⁻¹ * u) + 4) * δ)
        ((4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) r) ≤
        ENNReal.ofReal K * ENNReal.ofReal (96 * (c⁻¹ * resistanceFailureRate u)) +
          ENNReal.ofReal (B * Real.exp (-τ))) :
    ∀ᵐ x ∂ν, HasArbitrarilySmallCovers δ x := by
  unfold HasArbitrarilySmallCovers
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  by_contra h
  obtain ⟨ε,_,hε,hε'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr h)
  have he := ENNReal.ofReal_pos.mp hε
  have h₁ : Tendsto (fun τ : ℝ => B * Real.exp (-τ)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul B
  obtain ⟨τ,hτ,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (h₁.eventually (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨K,hK,hbound⟩ := hdom τ hτ
  have h₂ : Tendsto (fun u => K * (96 * (c⁻¹ * resistanceFailureRate u))) atTop (𝓝 0) := by
    simpa using ((rate_vanishes.const_mul c⁻¹).const_mul 96).const_mul K
  have h₃ : Tendsto (fun u => (4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u)))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun u => (4 / c) / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using (hh.const_mul 2).const_mul ((4802 / δ) ^ 2)
  obtain ⟨u,hu,hcu,hf,hg⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (((Real.tendsto_log_atTop.const_mul_atTop hc).eventually (eventually_ge_atTop 24)).and
    ((h₂.eventually (gt_mem_nhds (half_pos he))).and
    (h₃.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / ((i:ℝ)+1))))))).exists
  let R := (8 * (c⁻¹ * u) + 4) * δ
  let r := (R + 1).toNNReal
  apply hε'.not_ge
  refine (measure_mono ?_).trans ((hbound u hu hcu r).trans ?_)
  · intro x hx hgood
    exact hx ⟨r,R,_,Real.le_coe_toNNReal _,hg,hgood⟩
  · rw [← ENNReal.ofReal_mul hK.le]
    refine (add_le_add (ENNReal.ofReal_le_ofReal hf.le) (ENNReal.ofReal_le_ofReal hs.le)).trans ?_
    rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include T MI Slices in
theorem uniform_small_covers_of_tv (Q : QuotientClassicalGeometry)
    (hs : ∀ k : ℕ, WP.Stable 0 (k + 3)) (ν : Measure ProperGHP) [IsProbabilityMeasure ν]
    (htv : ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
      ((oldFilledRootLaw W (hs k) (wpFilledProperGHPObservation W (hs k))).map
        (fun x => measuredBall x r))
      (ν.map (fun x => measuredBall x r))) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂ν, HasArbitrarilySmallCovers δ x := by
  obtain ⟨δ,c,hδ,hc,hnew⟩ := wp_uniform_cover W Q
  obtain ⟨B,_,hdom⟩ := wp_filled_root_law_domination (Ω := ProperGHP) W T MI Slices
  refine ⟨δ,hδ,ae_small_covers ν (B := B) hc ?_⟩
  intro τ hτ
  obtain ⟨K,hK,hcomp⟩ := hdom τ hτ
  refine ⟨K,hK,?_⟩
  intro u hu hcu r
  let μ (k : ℕ) := oldFilledRootLaw W (hs k) (wpFilledProperGHPObservation W (hs k))
  let _ (k : ℕ) : IsProbabilityMeasure (μ k) :=
    old_filled_root_law_isProbabilityMeasure W (hs k) _
      (measurable_wpFilledProperGHPObservation W (hs k)) (by omega)
      (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable
  let R := (8 * (c⁻¹ * u) + 4) * δ
  let E := (4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))
  let D := coverFailure δ R E r
  have hd : MeasurableSet D := measurable_coverFailure _ _ _ _
  refine bound_of_ball_tv μ ν r (htv r) _
    ((measurable_goodBall δ R E).inter (smallVolumeWindow_measurable δ)).compl _ ?_
  intro k
  have h := hcomp (k+3) (by omega) (hs k) _ (measurable_wpFilledProperGHPObservation W (hs k))
    (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable
    (measurable_wp_filled_root_kernels W (hs k) Q).2.aemeasurable
    (D.indicator 1) (measurable_one.indicator hd) (fun x => by
      by_cases hx : x ∈ D <;> simp [hx])
  rw [lintegral_indicator_one hd,lintegral_indicator_one hd] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hnew u hu hcu r (k+3) (hs k)) bot_le) _)

end WP.V5.Spectral.PlanarCutoffs
