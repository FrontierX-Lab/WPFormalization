import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverMarkedNativeScreen
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverDegreeOneOpeningMean
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapLengthExceptions
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverOpeningBudgets

/-! The finite-cubic spectral branch of Theorem 18.1 from the original
degree-one opening of the actual pointed WP cap fibres. The precise
remaining joint chart and cutoff certificate are explicit below. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "M" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max => NativeCrossoverCandidates A hc T (β g) X

include Slices MI C₀ in
/-- Conditional finite-cubic (18.2). A measured majorant of physical
cutoff failure is enough; all statistical and spectral arguments,
including the marked P.3 error and exact normalization, are derived.
The physical certificate and weighted chart are needed only almost
everywhere in actual waist length. The enlarged Borel rejection test
keeps cutoff success on every retained cap. -/
theorem original_cubic_wp_spectral_prefix_of_degree_one_chart_ae (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChart : ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let K : ℝ := crossoverCutoffSize g
      let H₀ := crossoverTileThreshold g
      let Y := H₀+2+b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) ∧
      ∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure L,
        (physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}) :
    ∀ (r : ℕ) (J : ℕ → ℝ≥0),
      (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold b Cₑ g ≤ (J g : ℝ)) →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  obtain ⟨Cₒ,hCₒ,hFrom⟩ := exists_original_crossover_marked_bad_mean_from_degree_one_opening_ae
    Slices T MI n hn β hLabels
  let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
  let p g := Cₙ*((crossoverCutoffSize g:ℝ)^(-1/6:ℝ)*Real.log (crossoverCutoffSize g:ℝ))
  let h g := crossoverTileThreshold g
  let ρ g := p g+Cₒ/(h g)^2+(crossoverCapLength g)^2/16
  have hK : ∀ᶠ g in atTop, 3 ≤ (crossoverCutoffSize g:ℝ) :=
    crossover_cutoff_size_tendsto.eventually_ge_atTop 3
  have hp : ∀ᶠ g in atTop, 0≤p g := by
    filter_upwards [hK] with g hg
    exact mul_nonneg hN (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith)))
  have hρ₀ : ∀ᶠ g in atTop, 0 ≤ ρ g := by
    filter_upwards [hp] with g hg
    dsimp only [ρ]
    positivity
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h' := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp
      (original_cubic_screen_error_tendsto_zero P n hn c hcubic₀ hcubic Cₙ Cₒ b hb)
    simp only [ENNReal.toReal_zero,Function.comp_def] at h'
    apply h'.congr'
    filter_upwards [hρ₀] with g hg
    exact ENNReal.toReal_ofReal hg
  have hH : ∀ᶠ g in atTop, 2 ≤ h g := by
    have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    exact h.eventually_ge_atTop 2
  let ready (g : ℕ) (bad : ∀ X : M g, C g X → Prop) :=
    let B (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad X)).card:ℝ≥0∞)
    let L := crossoverCapLength g
    let K : ℝ := crossoverCutoffSize g
    let Y := h g+2+b⁻¹
    Measurable B ∧ (∫⁻ X, B X ∂μ g) ≤ ENNReal.ofReal (ρ g*m g) ∧
      ∀ (X : M g) (s : C g X), ¬bad X s →
        nativeCrossoverCapHasCutoff T (β g) X s
          (ENNReal.ofReal (Cₐ*(Real.sqrt K+L))) (ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y)))
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hReady : ∀ᶠ g in atTop, ∃ bad, ready g bad := by
    filter_upwards [hFrom,hChart,hH,hp,hρ₀,hK,eventually_ge_atTop (1:ℕ),
      crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀] with g hF hChart hgH hpg hργ hKg hg hδ
    obtain ⟨F,hFam,hMean⟩ := hF
    obtain ⟨E,hMeas,hInvariant,hDom⟩ := hChart
    let L := crossoverCapLength g
    let K : ℝ := crossoverCutoffSize g
    let Y := h g+2+b⁻¹
    let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
    let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
    let I := ↥(crossoverCapBand g)
    let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
    let Good (j : I) (o : O j) (x : PositiveLengths 1) :=
      physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E j o x
    have hGood (j : I) (o : O j) : ∀ᵐ x ∂positiveWaistWindowMeasure L, Good j o x :=
      (hDom j o).mono (fun _ hx => hx.1)
    choose E' hMeas' hInvariant' hInclusion hRejectAll hEqual using fun (j : I) (o : O j) =>
      exists_borel_screen_rejecting_null_waists Slices (T.cut o.val) (T.cut_stable o.val)
        L (Good j o) (hGood j o) (originalCapOrbitChild T o) (E j o) (hMeas j o) (hInvariant j o)
    have hSound (j : I) (o : O j) (x : PositiveLengths 1) :
        physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E' j o x := by
      by_cases hx : Good j o x
      · exact hx.trans (hInclusion j o x)
      · rw [hRejectAll j o x hx]
        exact subset_univ _
    obtain ⟨hMeasCount,hMeanCount⟩ := hMean E' (p g) (h g) hpg hgH hMeas' hInvariant'
      (fun j o => by
        filter_upwards [hDom j o,hEqual j o] with x hChart hEq
        obtain ⟨B,hs,V,R,D,realize,oldBad,hm,hdom,hold,hPre⟩ := hChart.2
        have hk : 3 ≤ crossoverCutoffSize g := by exact_mod_cast hKg
        have hBand := crossover_cap_band_size j.property
        have hRate := (crossover_resistance_budgets_on_band (crossoverCutoffSize g) (j.val+2)
          hk hBand.1 hBand.2).2.2.1
        have hOld' : wpProbability G 0 (j.val+1+2) oldBad ≤ ENNReal.ofReal (p g) :=
          hold.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRate hN))
        exact ⟨B,hs,V,R,D,realize,oldBad,hm,hdom,hOld',hEq.symm ▸ hPre⟩)
    refine ⟨nativeCrossoverMarkedBad T (β g) F E',?_⟩
    dsimp only [ready]
    simp_rw [native_crossover_marked_reject_count_eq Slices T]
    refine ⟨hMeasCount,?_,?_⟩
    · let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
      have hI := (original_crossover_cap_count_memLp T C₀ hδ (n:=n g) 1).integrable le_rfl
      have hμ : (∫⁻ X : M g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) = ENNReal.ofReal (m g) := by
        simpa only [ENNReal.ofReal_natCast,m] using
          (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun X => Nat.cast_nonneg (originalCrossoverCapCount H X)))).symm
      change _ ≤ ENNReal.ofReal (ρ g) * (∫⁻ X : M g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) at hMeanCount
      rw [hμ,← ENNReal.ofReal_mul hργ] at hMeanCount
      exact hMeanCount
    · intro X s hs
      exact native_crossover_cutoff_of_marked_good Slices T (β g) F E' (by omega) hFam _ _ hSound X s hs
  let reject (g : ℕ) : ∀ X : M g, C g X → Prop :=
    if hg : ∃ bad, ready g bad then hg.choose else fun _ _ => True
  have hReject : ∀ᶠ g in atTop, ready g (reject g) := by
    filter_upwards [hReady] with g hg
    dsimp only [reject]
    rw [dite_eq_left hg]
    exact hg.choose_spec
  exact original_cubic_wp_spectral_prefix_of_native_screen T W hG readout Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels b Cₐ Cₑ hb hA hE reject ρ hρ hρ₀
    (hReject.mono (fun _ hg => ⟨hg.1,hg.2.1⟩)) (hReject.mono (fun _ hg => hg.2.2))


include Slices MI C₀ in
/-- Pointwise-length chart version of the original finite-cubic branch. -/
theorem original_cubic_wp_spectral_prefix_of_degree_one_chart (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChart : ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let K : ℝ := crossoverCutoffSize g
      let H₀ := crossoverTileThreshold g
      let Y := H₀+2+b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o x, MeasurableSet (E j o x)) ∧
      (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
      ∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L) →
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}) :
    ∀ (r : ℕ) (J : ℕ → ℝ≥0),
      (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold b Cₑ g ≤ (J g : ℝ)) →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  apply original_cubic_wp_spectral_prefix_of_degree_one_chart_ae T W hG readout Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels b Cₐ Cₑ Cₙ hb hA hE hN
  filter_upwards [hChart] with g h
  dsimp only at h ⊢
  obtain ⟨E,hMeas,hInvariant,_hFib,hSound,hDom⟩ := h
  refine ⟨E,hMeas,hInvariant,?_⟩
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow
    (crossoverCapLength g))] with x hx
  exact ⟨hSound j o x,hDom j o x hx⟩

end WP.V5.DenseCapCount
