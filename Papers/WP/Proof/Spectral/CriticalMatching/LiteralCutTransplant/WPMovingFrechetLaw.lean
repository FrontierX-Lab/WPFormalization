import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGapCDF
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The probability law in (16.5), with the positive CDF extended at zero
and the actual weak convergence supplied by interval probabilities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory ProbabilityTheory WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.ActualSourceNoncompact
open scoped ENNReal NNReal _root_.Topology

private theorem edgeIntensityConstant_pos : 0 < edgeIntensityConstant := by
  unfold edgeIntensityConstant
  positivity

private def edgeFrechetCDF (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-edgeIntensityConstant/x) else 0

private theorem edgeFrechetCDF_zero_limit : Tendsto edgeFrechetCDF (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hκ := edgeIntensityConstant_pos
  have hInv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hDiv : Tendsto (fun x : ℝ => edgeIntensityConstant/x) (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp hInv (b/edgeIntensityConstant)] with x hx
    rw [div_eq_mul_inv,mul_comm]
    exact (div_le_iff₀ hκ).mp hx
  apply (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hDiv)).congr'
  filter_upwards [(show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)] with x hx
  simp only [Function.comp_def,edgeFrechetCDF,ite_eq_left hx,neg_div]

private def edgeFrechetStieltjes : StieltjesFunction ℝ where
  toFun := edgeFrechetCDF
  mono' := by
    intro x y hxy
    by_cases hx : 0 < x
    · have hy := hx.trans_le hxy
      simp only [edgeFrechetCDF,ite_eq_left hx,ite_eq_left hy,Real.exp_le_exp,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left edgeIntensityConstant_pos.le hx hxy)
    · simp only [edgeFrechetCDF,ite_eq_right hx]
      split_ifs <;> positivity
  right_continuous' := by
    intro x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · have h : edgeFrechetCDF =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact ite_eq_right (not_lt_of_gt hy)
      have hAt : ContinuousAt edgeFrechetCDF x := by
        rw [ContinuousAt,show edgeFrechetCDF x = 0 from ite_eq_right (not_lt_of_gt hx)]
        exact tendsto_const_nhds.congr' h.symm
      exact hAt.continuousWithinAt
    · apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto edgeFrechetCDF (𝓝[>] (0:ℝ)) (𝓝 (edgeFrechetCDF 0))
      rw [show edgeFrechetCDF 0 = 0 from ite_eq_right (lt_irrefl 0)]
      exact edgeFrechetCDF_zero_limit
    · have h : edgeFrechetCDF =ᶠ[𝓝 x] fun y => Real.exp (-edgeIntensityConstant/y) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ite_eq_left hy
      have hAt : ContinuousAt (fun y => Real.exp (-edgeIntensityConstant/y)) x :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hx.ne')
      have h' : ContinuousAt edgeFrechetCDF x := by
        rw [ContinuousAt,show edgeFrechetCDF x = _ from ite_eq_left hx]
        exact hAt.tendsto.congr' h.symm
      exact h'.continuousWithinAt

private theorem edgeFrechetStieltjes_atBot : Tendsto edgeFrechetStieltjes atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  exact (show edgeFrechetCDF x = 0 from ite_eq_right (not_lt.mpr hx)).symm

private theorem edgeFrechetStieltjes_atTop : Tendsto edgeFrechetStieltjes atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => -edgeIntensityConstant*x⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-edgeIntensityConstant)
  have h₁ := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Real.exp (-edgeIntensityConstant*x⁻¹) = edgeFrechetCDF x
  rw [edgeFrechetCDF,ite_eq_left hx,div_eq_mul_inv]

/-- The rate-one arrival gap law of (16.5), as its canonical real
Stieltjes probability measure. -/
def movingEdgeFrechetLaw : ProbabilityMeasure ℝ :=
  ⟨edgeFrechetStieltjes.measure,⟨by rw [edgeFrechetStieltjes.measure_univ edgeFrechetStieltjes_atBot
    edgeFrechetStieltjes_atTop,sub_zero,ENNReal.ofReal_one]⟩⟩

theorem movingEdgeFrechetLaw_cdf (x : ℝ) :
    (movingEdgeFrechetLaw : Measure ℝ).real (Iic x) =
      if 0 < x then Real.exp (-edgeIntensityConstant/x) else 0 := by
  have he := congrArg (fun f : StieltjesFunction ℝ => f x)
    (cdf_measure_stieltjesFunction edgeFrechetStieltjes edgeFrechetStieltjes_atBot edgeFrechetStieltjes_atTop)
  let : IsProbabilityMeasure edgeFrechetStieltjes.measure := movingEdgeFrechetLaw.property
  change edgeFrechetStieltjes.measure.real (Iic x) = edgeFrechetStieltjes x
  rw [← cdf_eq_real]
  exact he

private theorem weak_real_of_cdf_convergence (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hCDF : ∀ x : ℝ, Tendsto (fun g => (μ g : Measure ℝ).real (Iic x)) atTop (𝓝 ((ν : Measure ℝ).real (Iic x)))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,_,rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨p,hp,hsub⟩ := (nhds_basis_Ioo x).mem_iff.mp (hU.mem_nhds hx)
    obtain ⟨b,hxb,hbp⟩ := exists_between hp.2
    refine ⟨Ioc p.1 b,⟨p.1,b,hp.1.trans hxb,rfl⟩,
      mem_of_superset (Ioo_mem_nhds hp.1 hxb) Ioo_subset_Ioc_self,?_⟩
    exact (show Ioc p.1 b ⊆ Ioo p.1 p.2 from fun _ hy => ⟨hy.1,hy.2.trans_lt hbp⟩).trans hsub
  · rintro _ ⟨a,b,hab,rfl⟩
    change Tendsto (fun g => (μ g) (Ioc a b)) atTop (𝓝 (ν (Ioc a b)))
    have hre (ρ : Measure ℝ) [IsFiniteMeasure ρ] : ρ.real (Ioc a b) = ρ.real (Iic b)-ρ.real (Iic a) := by
      rw [← Iic_sdiff_Iic]
      exact measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic
    have h := (hCDF b).sub (hCDF a)
    simp_rw [← hre] at h
    simpa using h

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

/-- The distribution of the original uncapped gap is determined by
its positive-argument Fréchet CDF, with the true WP observable. -/
theorem wp_moving_actual_gap_frechet_law_of_cdf
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hCDF : ∀ x > 0, Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 ≤ x})
      atTop (𝓝 (Real.exp (-edgeIntensityConstant/x)))) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id := by
  classical
  let μ (g : ℕ) := wpProbability G g (n g)
  let F (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
  have hActual : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) ∧ Measurable (F g) := by
    filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hPos hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hn : 0 < n g := by
      by_contra! h
      have he : n g = 0 := by omega
      simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hPos
    refine ⟨wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs),?_⟩
    have he : sourceActualGap W hG g (n g) = fun X => firstGap (sourceActualPoint W hG Q g (n g) X) := by
      funext X
      rw [sourceActualPoint_of_stable W hG Q g (n g) hs,sourceActualGap,dite_eq_left hs]
      exact (firstGap_actual_measure (sourceLift W g (n g) hs X).group (hG g (n g) hs X)
        (Q.lowCounting g (n g) hs X) (actual_source_cusp_not_compact W g (n g) hs X hn)).symm
    dsimp only [F]
    rw [he]
    exact (measurable_const.sub (firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g (n g)))).div measurable_const
  have hSupply (g : ℕ) : ∃ ν : ProbabilityMeasure ℝ,
      IsProbabilityMeasure (μ g) ∧ Measurable (F g) → (ν : Measure ℝ) = Measure.map (F g) (μ g) := by
    by_cases h : IsProbabilityMeasure (μ g) ∧ Measurable (F g)
    · let := h.1
      exact ⟨⟨Measure.map (F g) (μ g),⟨by rw [Measure.map_apply h.2 MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩,
        fun _ => rfl⟩
    · exact ⟨⟨Measure.dirac 0,inferInstance⟩,fun h' => (h h').elim⟩
  choose laws hL using hSupply
  have hLaws : ∀ᶠ g in atTop, (laws g : Measure ℝ) = Measure.map (F g) (μ g) := hActual.mono hL
  have hPositive (x : ℝ) (hx : 0 < x) : Tendsto (fun g => (μ g).real {X | F g X ≤ x}) atTop
      (𝓝 (edgeFrechetCDF x)) := by
    rw [edgeFrechetCDF,ite_eq_left hx]
    exact hCDF x hx
  have hAll (x : ℝ) : Tendsto (fun g => (μ g).real {X | F g X ≤ x}) atTop (𝓝 (edgeFrechetCDF x)) := by
    by_cases hx : 0 < x
    · exact hPositive x hx
    rw [edgeFrechetCDF,ite_eq_right hx]
    apply tendsto_order.mpr
    refine ⟨fun z hz => Eventually.of_forall fun _ => hz.trans_le measureReal_nonneg,?_⟩
    intro z hz
    have hSmall : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y ∧ edgeFrechetCDF y < z :=
      (show ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
        (edgeFrechetCDF_zero_limit.eventually (gt_mem_nhds hz))
    obtain ⟨y,hy,hyz⟩ := hSmall.exists
    filter_upwards [(hPositive y hy).eventually (gt_mem_nhds hyz)] with g hg
    let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    have hsub : {X | F g X ≤ x} ⊆ {X | F g X ≤ y} :=
      fun _ (h : _ ≤ x) => h.trans ((le_of_not_gt hx).trans hy.le)
    exact (measureReal_mono hsub).trans_lt hg
  have hWeak : Tendsto laws atTop (𝓝 movingEdgeFrechetLaw) := by
    apply weak_real_of_cdf_convergence
    intro x
    rw [movingEdgeFrechetLaw_cdf]
    apply (hAll x).congr'
    filter_upwards [hActual,hLaws] with g hg he
    simp only [measureReal_def,he,Measure.map_apply hg.2 measurableSet_Iic]
    rfl
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f).congr'
  filter_upwards [hActual,hLaws] with g hg he
  rw [he,integral_map hg.2.aemeasurable f.continuous.measurable.aestronglyMeasurable]

/-- The original, uncapped actual gap defect converges in distribution to
the Fréchet law in (16.5). The model-count law and the count matching used
in the paper are the explicit moving-probability inputs. -/
theorem wp_moving_actual_gap_frechet_law_of_model_law
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hModel : ∀ a > 0, LawConverges (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2))
      (productPoissonMeasure (fun _ => Real.toNNReal (edgeIntensityConstant/a))) (fun z => z))
    (hMatch : ∀ a > 0, Tendsto (fun g => (wpProbability G g (n g)).real {X |
      movingSourcePrefixCount hG Q g (n g) a X ≠ pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)})
      atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id :=
  wp_moving_actual_gap_frechet_law_of_cdf hG Q n hPos
    (wp_moving_actual_gap_frechet_cdf_of_model_law hG Q n hPos hModel hMatch)

end WP.V5.Stage1.LiteralCutTransplant
