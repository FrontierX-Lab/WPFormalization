import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountAtQuarter
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingSimplePrefix
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalMixedDiscard

/-! End-to-end fixed-rank existence from the actual original-geometry
producer of Theorem 16.1, with its same native and retained geometric inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PantsEnergy
open WP.V5.Spectral.HeckeScalarProof
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

/-- Each fixed positive spectral rank lies below one quarter with probability
tending to one. The buffered lower count and a single original model Poisson
window suffice for this part of Theorem 16.1. -/
theorem wp_actual_moving_fixed_rank_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {T : MulticurveTopology.{u,v,w,uT} G H}
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (D : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource D M) (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (j : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X}) atTop (𝓝 1) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let c (g : ℕ) := cuspScale g (n g)
  let Bad (g : ℕ) := {X | sourcePositiveCount W hG Q g (n g) (1/4) X < (j : ℝ≥0∞)}
  let (g : ℕ) : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  have hProb : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  have hBad : Tendsto (fun g => μ g (Bad g)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun ε hε => (not_lt_of_ge bot_le hε).elim, fun ε hε => ?_⟩
    have hPoi := ENNReal.tendsto_ofReal (finite_poisson_lower_tail_tendsto_zero j)
    rw [ENNReal.ofReal_zero] at hPoi
    obtain ⟨r,hr,hrSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hPoi.eventually_lt_const hε)).exists
    let κ := edgeIntensityConstant
    have hκ : 0<κ := by unfold κ edgeIntensityConstant; positivity
    let a := κ/(4*r)
    have ha : 0<a := div_pos hκ (by positivity)
    have hRate : κ/(2*a)-κ/(4*a) = r := by
      dsimp only [a]
      field_simp [hκ.ne',hr.ne']
      ring
    have hRate' : (Real.toNNReal (edgeIntensityConstant/(2*a)-edgeIntensityConstant/(4*a)):ℝ) = r := by
      change (Real.toNNReal (κ/(2*a)-κ/(4*a)):ℝ) = r
      rw [hRate,Real.coe_toNNReal _ hr.le]
    let t (b : ℝ) (g : ℕ) := 1/4-b*(c g)^2
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) (i : Fin 1) :=
      pantsEnergyCount H X (t (2*a) g)-pantsEnergyCount H X (t (4*a) g)
    let PGood (g : ℕ) := {X | (pantsEnergyCount H X (t (2*a) g):ℝ≥0∞) ≤
      sourcePositiveCount W hG Q g (n g) (t a g) X}
    have hPLaw := wp_moving_model_mixed_poisson_of_original_catalogue AC Cuts RG MI n
      (fun g hs X => sourceLift W g (n g) hs X) B hc hclog
      (2*a) (fun _ : Fin 1 => 2*a) (fun _ => 4*a)
      (by positivity) (fun _ => le_rfl) (fun _ => by linarith)
      (fun i k hk => (hk (Subsingleton.elim i k)).elim)
    have hZ : ∀ᶠ g in atTop, Measurable (Z g) := by
      filter_upwards [hPos] with g hg
      have hT (b : ℝ) (hb : 0<b) :
          Measurable (fun X : G.Moduli g (n g) (fun _ => 0) => pantsEnergyCount H X (t b g)) :=
        pantsEnergyCount_measurable_below_quarter H _ (sub_lt_self _ (mul_pos hb (sq_pos_of_pos hg)))
      exact Measurable.of_eval fun _ => (hT (2*a) (by positivity)).sub (hT (4*a) (by positivity))
    have hSmallZ := product_poisson_lower_count_probability μ Z _ hZ hPLaw 0 j
    simp only [hRate'] at hSmallZ
    have hMatch := wp_moving_count_probability_of_original_good_discard AC Cuts W n MI D M N FF hs03
      hG Q hc hclog a a ha ha (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a ha)
    have hMatch' : Tendsto (fun g => μ g (PGood g)) atTop (𝓝 1) := by
      simpa only [PGood,μ,t,c,two_mul] using hMatch
    have hErr := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (1:ℝ≥0∞)).comp hMatch'
    rw [tsub_self] at hErr
    have hSum := hSmallZ.add hErr
    rw [add_zero] at hSum
    filter_upwards [hSum.eventually_lt_const hrSmall,hProb,hPos] with g hg hp hcg
    let := hp
    have hMeasGood : MeasurableSet (PGood g) :=
      measurableSet_le ((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
        (pantsEnergyCount_measurable_below_quarter H _
          (sub_lt_self _ (mul_pos (by positivity : 0<2*a) (sq_pos_of_pos hcg)))))
        (sourcePositiveCount_measurable W hG Q g (n g) _)
    have hSub : Bad g ⊆ {X | Z g X 0 < j} ∪ (PGood g)ᶜ := by
      intro X hX
      by_cases hGood : X ∈ PGood g
      · left
        have hMono : sourcePositiveCount W hG Q g (n g) (t a g) X ≤
            sourcePositiveCount W hG Q g (n g) (1/4) X := by
          by_cases hs : WP.Stable g (n g)
          · rw [sourcePositiveCount_of_stable W hG Q g (n g) hs (t a g),
                sourcePositiveCount_of_stable W hG Q g (n g) hs (1/4)]
            exact measure_mono (fun _ hy => hy.trans (sub_le_self _ (mul_nonneg ha.le (sq_nonneg _))))
          · simp only [sourcePositiveCount,dite_eq_right hs,le_rfl]
        exact_mod_cast (show (Z g X 0:ℝ≥0∞) < (j:ℝ≥0∞) from
          ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hGood.trans hMono)).trans_lt hX)
      · exact Or.inr hGood
    apply lt_of_le_of_lt ((measure_mono hSub).trans (measure_union_le _ _))
    rw [measure_compl hMeasGood (measure_ne_top _ _),measure_univ]
    exact hg
  have hComp := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0:ℝ≥0∞)).comp hBad
  simp only [tsub_zero] at hComp
  apply hComp.congr'
  filter_upwards [hProb] with g hp
  let := hp
  have hMeas : MeasurableSet (Bad g) :=
    measurableSet_lt (sourcePositiveCount_measurable W hG Q g (n g) _) measurable_const
  change 1-μ g (Bad g) = μ g {X | (j:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X}
  rw [← measure_univ (μ := μ g),← measure_compl hMeas (measure_ne_top _ _)]
  congr 1
  ext X
  change ¬ sourcePositiveCount W hG Q g (n g) (1/4) X < (j:ℝ≥0∞) ↔
    (j:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X
  exact not_lt

/-- Under the original scale regime, the verified native-geometry producer
of the spectral process yields existence of each fixed positive rank below
one quarter with probability tending to one. -/
theorem wp_actual_moving_fixed_rank_of_original_geometry
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (j : ℕ)
    (hGeometry : ∀ (a : ℝ), 0 < a → ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.ambient.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A.ambient X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)))

    (hBins : ∀ (d : ℕ) (a₀ : ℝ) (ha₀ : 0<a₀) (a b : Fin d→ℝ) (hMin : ∀ i,a₀≤a i),
      (∀ i,a i<b i) →
      DisjointWindows EdgeDeficit (fun i => movingDeficitWindow (a i) (b i) (ha₀.trans_le (hMin i))) →
      ∃ Good : ∀ g, G.Moduli g (n g) (fun _=>0) → Fin d→ℕ,
      (∀ᶠ g in atTop, Measurable (Good g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _=>0),
        ∃ γ : (Σ i : Fin d,Fin (Good g X i)) → H.Primitive g (n g) X,
          Function.Injective γ ∧
          (∀ p : Σ i : Fin d,Fin (Good g X i),
            a p.1 ≤ waistProfile (H.length (γ p))/(cuspScale g (n g))^2 ∧
              waistProfile (H.length (γ p))/(cuspScale g (n g))^2 < b p.1) ∧
          (∀ p, ∃ U : Finset (Fin (n g)), H.planarSide (γ p) = some U ∧ U.card = 2) ∧
          (∀ p q, p ≠ q → T.disjoint (γ p) (γ q))) ∧
      ∀ α : Fin d→ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        let c := cuspScale g (n g)
        ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
          let i := (movingBinSlot α j).1
          Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))-
          ∏ i,(Good g X i).descFactorial (α i):ℕ):ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X}) atTop (𝓝 1) :=
  wp_actual_moving_at_least_count_below_quarter hG Q n
    (original_moving_log_waist_regime n hc hclog).1
    (wp_moving_actual_vague_and_tail_means_of_original_geometry A B W D T AC Cuts MI FF hs03 hG Q
      S R b FS BG J PC n hc hclog hGeometry hBins) j

/-- At the same explicit original growth and geometry conditions, the
first `j` actual positive modes below one quarter exist and are simple
with probability tending to one. -/
theorem wp_actual_moving_simple_prefix_of_original_geometry
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (j : ℕ)
    (hGeometry : ∀ (a : ℝ), 0 < a → ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.ambient.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A.ambient X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)))

    (hBins : ∀ (d : ℕ) (a₀ : ℝ) (ha₀ : 0<a₀) (a b : Fin d→ℝ) (hMin : ∀ i,a₀≤a i),
      (∀ i,a i<b i) →
      DisjointWindows EdgeDeficit (fun i => movingDeficitWindow (a i) (b i) (ha₀.trans_le (hMin i))) →
      ∃ Good : ∀ g, G.Moduli g (n g) (fun _=>0) → Fin d→ℕ,
      (∀ᶠ g in atTop, Measurable (Good g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _=>0),
        ∃ γ : (Σ i : Fin d,Fin (Good g X i)) → H.Primitive g (n g) X,
          Function.Injective γ ∧
          (∀ p : Σ i : Fin d,Fin (Good g X i),
            a p.1 ≤ waistProfile (H.length (γ p))/(cuspScale g (n g))^2 ∧
              waistProfile (H.length (γ p))/(cuspScale g (n g))^2 < b p.1) ∧
          (∀ p, ∃ U : Finset (Fin (n g)), H.planarSide (γ p) = some U ∧ U.card = 2) ∧
          (∀ p q, p ≠ q → T.disjoint (γ p) (γ q))) ∧
      ∀ α : Fin d→ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        let c := cuspScale g (n g)
        ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
          let i := (movingBinSlot α j).1
          Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))-
          ∏ i,(Good g X i).descFactorial (α i):ℕ):ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | MovingSimplePrefix j (movingSourceDeficitPoint hG Q g (n g) X)}) atTop (𝓝 1) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let E (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | MovingSimplePrefix j (movingSourceDeficitPoint hG Q g (n g) X)}
  let F (g : ℕ) := (E g)ᶜ
  have h := wp_moving_actual_vague_and_tail_means_of_original_geometry A B W D T AC Cuts MI FF hs03 hG Q
    S R b FS BG J PC n hc hclog hGeometry hBins
  have hFailReal := wp_actual_moving_simple_prefix_probability hG Q n
    (original_moving_log_waist_regime n hc hclog).1 h j
  have hF (g : ℕ) : F g =
      {X | ¬ MovingSimplePrefix j (movingSourceDeficitPoint hG Q g (n g) X)} := by
    ext X
    rfl
  have hFail' : Tendsto (fun g => ENNReal.ofReal ((μ g).real (F g))) atTop (𝓝 0) := by
    simpa only [μ,hF,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hFailReal
  have hFail : Tendsto (fun g => μ g (F g)) atTop (𝓝 0) := by
    apply hFail'.congr'
    refine Eventually.of_forall (fun g => ?_)
    let := wpProbability_isFinite G g (n g)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hNear : Tendsto (fun g => 1-μ g (F g)) atTop (𝓝 (1:ℝ≥0∞)) := by
    have hCont := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0:ℝ≥0∞)).comp hFail
    simpa only [Function.comp_def,tsub_zero] using hCont
  have hProb : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  change Tendsto (fun g => μ g (E g)) atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNear tendsto_const_nhds ?_ ?_
  · filter_upwards [hProb] with g hp
    let := hp
    have hUnion : E g ∪ F g = Set.univ := Set.union_compl_self _
    have hTotal : μ g (E g ∪ F g) = 1 := by rw [hUnion,measure_univ]
    exact tsub_le_iff_right.mpr (hTotal.symm.trans_le (measure_union_le _ _))
  · filter_upwards [hProb] with g hp
    let := hp
    exact (measure_mono (Set.subset_univ (E g))).trans_eq measure_univ

end WP.V5.Stage1.LiteralCutTransplant
