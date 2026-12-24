import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverMarkedMean
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCapFibre
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverTrialScales
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverSecondMoment

/-! The physical cubic mean uses only the genuine degree-one opening
sector on each selected WP fibre. The paper's cutoff and height scales
give the uniform vanishing rejection fraction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.Brownian.BC.Common
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)

include MI in
/-- The marked P.4 bad-cap expectation uses only the dominated degree-one
chart on the exact child fibre of each original waist. It keeps the
original sharp quadratic defect with no higher-degree chart premise. -/
theorem exists_original_crossover_marked_bad_mean_from_degree_one_opening_ae (hn : DenseGrowth n)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) L
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (p h : ℝ), 0 ≤ p → 2 ≤ h →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure L,
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (W : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs W R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices L (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (p+C/h^2+L^2/16) *
          ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g (n g) := by
  obtain ⟨C,hC,hFibre⟩ := actual_opened_cap_child_fibre_bad_probability_of_degree_one_chart_ae T
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop (2:ℕ),
    crossover_cutoff_size_tendsto.eventually_ge_atTop (3:ℝ)] with g hg hn₂ hk₀
  have hk₁ : 3 ≤ crossoverCutoffSize g := by exact_mod_cast hk₀
  obtain ⟨F,hF,hEstimate⟩ := exists_original_crossover_marked_bad_mean_bound_ae Slices T MI
    hg hn₂ (β g) (hLabels g (by unfold WP.Stable; omega))
  refine ⟨F,hF,?_⟩
  intro E p h hp hh hm hi hSource
  refine hEstimate E (ENNReal.ofReal (p+C/h^2+(crossoverCapLength g)^2/16))
    ENNReal.ofReal_ne_top hm hi ?_
  intro j o
  filter_upwards [hSource j o, ae_restrict_mem (measurableSet_positiveWaistWindow
    (crossoverCapLength g))] with x hChart hx
  rintro ⟨base⟩
  have hE := measurable_bad_cut_child_section Slices (T.cut o.val) (T.cut_stable o.val)
    (originalCapOrbitChild T o) (E j o) (hm j o) x base
  have hLower := (crossover_cap_band_size j.property).1
  have hN : 2 ≤ j.val+1 := by omega
  obtain ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,hOpen⟩ := hChart
  have hResult := hFibre g (n g) (j.val+1) hN B hs W R D o x realize
    hmR hLaw oldBad (E j o x) hE p h hp hh hOld hOpen
  refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num))

include MI in

/-- The original pointwise-chart estimate, from the same AE length law. -/
theorem exists_original_crossover_marked_bad_mean_from_degree_one_opening (hn : DenseGrowth n)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) L
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (p h : ℝ), 0 ≤ p → 2 ≤ h →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L) →
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (W : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs W R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p ∧
          (realize ∘ D.encode) ⁻¹' E j o x ⊆
            oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices L (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (p+C/h^2+L^2/16) *
          ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g (n g) := by
  obtain ⟨C,hC,hReady⟩ :=
    exists_original_crossover_marked_bad_mean_from_degree_one_opening_ae Slices T MI n hn β hLabels
  refine ⟨C,hC,?_⟩
  filter_upwards [hReady] with g h
  dsimp only at h ⊢
  obtain ⟨F,hF,hBound⟩ := h
  refine ⟨F,hF,?_⟩
  intro E p h hp hh hm hi _hE hSource
  refine hBound E p h hp hh hm hi ?_
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow
    (crossoverCapLength g))] with x hx
  obtain ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,hOpen⟩ := hSource j o x hx
  exact ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,Eventually.of_forall (fun _ hx => hOpen hx)⟩

/-- On the paper's exact finite-cubic schedule, the cutoff failure, tile
height failure and even the sharp opening defect are collectively o(1). -/
theorem original_cubic_screen_error_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (Cₙ Cₒ b : ℝ) (hb : 0 < b) :
    Tendsto (fun g =>
      ENNReal.ofReal (Cₙ * ((crossoverCutoffSize g:ℝ)^(-1/6:ℝ) *
        Real.log (crossoverCutoffSize g:ℝ)) +
        Cₒ / (crossoverTileThreshold g)^2 + (crossoverCapLength g)^2/16)) atTop (𝓝 0) := by
  have hN := (crossover_trial_scales_vanish P n hn c hc hCubic b hb).1.const_mul Cₙ
  rw [mul_zero] at hN
  have hH : Tendsto crossoverTileThreshold atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hO : Tendsto (fun g => Cₒ / (crossoverTileThreshold g)^2) atTop (𝓝 0) := by
    have hHi : Tendsto (fun g => (crossoverTileThreshold g)⁻¹) atTop (𝓝 0) :=
      hH.inv_tendsto_atTop
    simpa only [div_eq_mul_inv,← inv_pow,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (hHi.pow 2).const_mul Cₒ
  have hL := (crossover_cap_length_tendsto_zero.pow 2).div_const 16
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hL
  have hFinal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hN.add hO).add hL)
  simpa only [add_zero,ENNReal.ofReal_zero,Function.comp_def] using hFinal

end WP.V5.DenseCapCount
