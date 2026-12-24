import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapLimit
import Papers.WP.Proof.Probability.PointMeasureMapping
import Papers.WP.Proof.Probability.PointMeasureRestriction

/-! The score projection of the literal compact-mark native cap process. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Classical BigOperators _root_.Topology
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps WP.V5.EndpointWaists

/-- Restrict to the original compact mark window and project onto the
    score coordinate. The pushing map preserves all cap multiplicities. -/
def projectCompactNativeScore (a b : CapPositiveMark) (ξ : PointMeasure CapScoreMarkSpace) :
    PointMeasure ℝ≥0 :=
  borelPointMeasureMap Prod.fst measurable_fst
    (pointMeasureRestrict (univ ×ˢ Ioc a b) (MeasurableSet.univ.prod measurableSet_Ioc) ξ)

theorem measurable_projectCompactNativeScore (a b : CapPositiveMark) :
    Measurable (projectCompactNativeScore a b) :=
  (measurable_borelPointMeasureMap Prod.fst measurable_fst).comp
    (measurable_pointMeasureRestrict _ (MeasurableSet.univ.prod measurableSet_Ioc))

theorem projectCompactNativeScore_mass (a b : CapPositiveMark) (ξ : PointMeasure CapScoreMarkSpace)
    (Q : Set ℝ≥0) (hQ : MeasurableSet Q) :
    (projectCompactNativeScore a b ξ).toMeasure Q = ξ.toMeasure (Q ×ˢ Ioc a b) := by
  let M : Set CapScoreMarkSpace := univ ×ˢ Ioc a b
  let hM : MeasurableSet M := MeasurableSet.univ.prod measurableSet_Ioc
  have hFin (C : Set ℝ≥0) (hC : IsCompact C) :
      (pointMeasureRestrict M hM ξ).toMeasure (Prod.fst ⁻¹' C) < ⊤ := by
    change (ξ.toMeasure.restrict M) (Prod.fst ⁻¹' C) < ⊤
    rw [Measure.restrict_apply (hC.measurableSet.preimage measurable_fst)]
    apply (measure_mono ?_).trans_lt (hC.prod (capMarkIocWindow a b).compactClosure).measure_lt_top
    intro x hx
    exact ⟨hx.1,subset_closure hx.2.2⟩
  change (borelPointMeasureMap Prod.fst measurable_fst (pointMeasureRestrict M hM ξ)).toMeasure Q = _
  rw [borelPointMeasureMap_toMeasure Prod.fst measurable_fst _ hFin,Measure.map_apply measurable_fst hQ]
  change ξ.toMeasure.restrict M (Prod.fst ⁻¹' Q) = _
  rw [Measure.restrict_apply (hQ.preimage measurable_fst)]
  congr 1
  ext x
  exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,mem_univ _,hx.2⟩⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include Slices C MI in
/-- The actual marked cap law gives a Poisson score process on each
    compact positive mark interval, on the original WP samples. -/
theorem original_native_compact_score_poisson (ns : ℕ → ℕ) (hn : DenseGrowth ns)
    (hsub : Tendsto (fun g => (ns g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (β : ∀ g (X : G.Moduli g (ns g) (fun _ => 0)), Fin (ns g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (ns g) X).surface).group)
    (hLabels : ∀ g (hs : WP.Stable g (ns g)), SourceLabelsAgree A hc (β g) W₀ hs)
    (a b : CapPositiveMark) (hab : a < b) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 (compactMarkScoreIntensity (a:ℝ) (b:ℝ)) Q ∧
      LawConverges (fun g => wpProbability G g (ns g))
        (fun g X => projectCompactNativeScore a b (nativeMarkedCapPoint A hc T (β g) X)) Q id := by
  let μ := fun g => wpProbability G g (ns g)
  let Ξ (g : ℕ) (X : G.Moduli g (ns g) (fun _ => 0)) := nativeMarkedCapPoint A hc T (β g) X
  let F (g : ℕ) (X : G.Moduli g (ns g) (fun _ => 0)) := projectCompactNativeScore a b (Ξ g X)
  let ν := compactMarkScoreIntensity (a:ℝ) (b:ℝ)
  let Q := poissonPointProcessLaw ν
  have hQ := poissonPointProcessLaw_isPoisson ν
  have hprob := WP.Spectral.wpProbability_eventually_probability P G ns
    ((dense_cusps_tendsto ns hn).eventually_ge_atTop 1)
  have hF : ∀ᶠ g in atTop, AEMeasurable (F g) (μ g) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),(dense_cusps_tendsto ns hn).eventually_ge_atTop 2]
      with g hg hn₂
    exact ((measurable_projectCompactNativeScore a b).comp
      (nativeMarkedCapPoint_measurable A hc T (β g) W₀ Slices MI hg hn₂ (hLabels g _))).aemeasurable
  refine ⟨Q,hQ,?_⟩
  apply pointMeasure_vague_of_semiring_count_laws_proved ℝ≥0 μ F hprob hF ν
    nnrealRationalWindows (nnrealRationalWindows_basis ν) Q hQ
  intro d B hB hDis
  have hex (i : Fin d) : ∃ p : ℚ × ℚ, nnrealRationalWindow p.1 p.2 = B i := hB i
  choose AB hAB using hex
  let t (i : Fin d) := Real.toNNReal ((AB i).2 : ℝ)
  let s (i : Fin d) := min (Real.toNNReal ((AB i).1 : ℝ)) (t i)
  have hst (i : Fin d) : s i ≤ t i := min_le_right _ _
  have hWindow (i : Fin d) : (B i).carrier \ {0} = Ioc (s i) (t i) := by
    rw [← hAB i,nnreal_rational_window_sdiff_zero]
  have hDis' : Pairwise (fun i j : Fin d =>
      Disjoint (Ioc (s i:ℝ) (t i:ℝ) ×ˢ Ioc (a:ℝ) (b:ℝ))
        (Ioc (s j:ℝ) (t j:ℝ) ×ˢ Ioc (a:ℝ) (b:ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    let y : ℝ≥0 := ⟨x.1,(s i).property.trans hxi.1.1.le⟩
    have hy (j : Fin d) (hx : x.1 ∈ Ioc (s j:ℝ) (t j:ℝ)) : y ∈ (B j).carrier := by
      have h : y ∈ Ioc (s j) (t j) := hx
      rw [←hWindow] at h
      exact h.1
    exact Set.disjoint_left.mp (hDis hij) (hy i hxi.1) (hy j hxj.1)
  have hr (i : Fin d) : windowRates ℝ≥0 ν B i =
      Real.toNNReal (((t i:ℝ)^2-(s i:ℝ)^2)*(capMarkGammaLaw : Measure ℝ).real (Ioc (a:ℝ) (b:ℝ))) := by
    apply ENNReal.coe_inj.mp
    change (windowRates ℝ≥0 ν B i : ℝ≥0∞) = ENNReal.ofReal _
    rw [windowRates_coe,← measure_sdiff_null (measure_singleton (μ:=ν) (0:ℝ≥0)),hWindow]
    exact compactMarkScoreIntensity_Ioc (a:ℝ) (b:ℝ) (s i) (t i)
  rw [funext hr]
  have hLimit := original_native_marked_rectangle_count_law A hc T W₀ Slices MI C ns hn hsub β hLabels
    s t (fun _ => (a:ℝ)) (fun _ => (b:ℝ)) hst (fun _ => a.property) (fun _ => hab) hDis'
  let T₀ := ∑ i, (t i:ℝ)
  let B₀ := ∑ _ : Fin d, (b:ℝ)
  have ht₀ (i : Fin d) : (t i:ℝ) ≤ T₀ :=
    Finset.single_le_sum (fun j _ => (t j).property) (Finset.mem_univ i)
  have hb₀ (i : Fin d) : (b:ℝ) ≤ B₀ :=
    Finset.single_le_sum (f:=fun _ : Fin d => (b:ℝ)) (fun _ _ => b.property.le) (Finset.mem_univ i)
  intro f
  apply (hLimit f).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto ns hn).eventually_ge_atTop 2]
    with g hg hn₂
  congr 1
  funext X
  congr 1
  funext i
  apply Nat.cast_injective (R:=ℝ≥0∞)
  rw [windowCountVector,←PointMeasure.count_spec,projectCompactNativeScore_mass _ _ _ _ (B i).measurableSet]
  calc
    _ = (Ξ g X).toMeasure (Ioc (s i) (t i) ×ˢ Ioc a b) :=
      (nativeMarkedCapPoint_rectangle_count A hc T (β g) X T₀ hg hn₂ B₀ s t (fun _ => (a:ℝ))
        (fun _ => (b:ℝ)) i (hst i) (ht₀ i) (Ioc_subset_Ioc a.property.le (hb₀ i))).symm
    _ = (Ξ g X).toMeasure ((B i).carrier ×ˢ Ioc a b) := by
      rw [←hWindow]
      have he : (((B i).carrier \ {0}) ×ˢ Ioc a b) =
          ((B i).carrier ×ˢ Ioc a b) \ ({0} ×ˢ univ) := by
        rw [prod_sdiff_prod, sdiff_univ, prod_empty, empty_union]
      rw [he]
      exact measure_sdiff_null (nativeMarkedCapPoint_zero_score T A hc hg hn₂ (β g) X)

end WP.V5.Stage1.PruningCapScoreComparison
