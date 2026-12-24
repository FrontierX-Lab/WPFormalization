import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadWindow
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCapFibre
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicCenteredBudgets
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverOpeningBudgets

/-! In the subcubic score window, the degree-one chart suffices for
the original marked P.3 expectation. The integrated actual quadratic
waist defect is retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Spectral.PlanarCutoffs

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)

include MI in
/-- Quantitative (P.3) given the joint physical screen and the
dominated degree-one BMZ chart on each selected child, with the
full quadratic defect integrated in the original score windows. -/
theorem exists_original_subcubic_marked_bad_mean_from_degree_one_opening_ae (hn : DenseGrowth n)
    (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (t Cₙ : ℝ) (ht : 0 ≤ t) (hCₙ : 0 ≤ Cₙ)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let h := (denseCollapseCutoffs P g (n g)).2.2
      let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x)),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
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
          wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal
            (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val+2)
          (F j) (E j)).card : ℝ≥0∞)
      let bound := ENNReal.ofReal (4*t^2*(p+C/h^2)+(t^4/4)*
        (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4))
      Measurable B ∧ (∫⁻ X, B X ∂wpProbability G g (n g)) ≤ bound ∧
        wpProbability G g (n g) {X | 1 ≤ B X} ≤ bound := by
  classical
  obtain ⟨C,hC,hFibre⟩ := actual_opened_cap_child_fibre_bad_probability_of_degree_one_chart_ae T
  refine ⟨C,hC,?_⟩
  obtain ⟨hK,_,_,hH,_⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub 1
  filter_upwards [exists_original_marked_bad_window_mean_bound_ae Slices T MI n hn hsub t ht β hLabels,
    hK.eventually_ge_atTop 3, hH.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hWindow hKg hh hg hng
  let K := (denseCollapseCutoffs P g (n g)).1
  let h := (denseCollapseCutoffs P g (n g)).2.2
  let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
  have hp : 0 ≤ p := by
    have hK₁ : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 3).trans hKg
    exact mul_nonneg hCₙ (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK₁) _)
      (Real.log_nonneg hK₁))
  dsimp only at hWindow ⊢
  obtain ⟨F,hF,hEstimate⟩ := hWindow
  refine ⟨F,hF,?_⟩
  intro E hm hi hSource
  have hd : 0 ≤ p+C/h^2 := add_nonneg hp (by positivity)
  have hPoint := hEstimate E (p+C/h^2) hd hm hi
  have hBound := hPoint (by
    intro j o
    filter_upwards [hSource j o, ae_restrict_mem (measurableSet_positiveWaistWindow
      (capScoreRadius P g (n g) (j.val+2) t))] with x hChart hx
    rintro ⟨base⟩
    have hE := measurable_bad_cut_child_section Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) (E j o) (hm j o) x base
    have hIndex : j.val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) := j.property
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    have hmark : capMark g (n g) (j.val+2) ∈ Icc (1:ℝ) 2 := hIndex.2
    have hBand := subcubic_cap_size_band P hg hng hmark
    have hN : 2 ≤ j.val+1 := by
      by_contra! hsmall
      have hj : j.val = 0 := by omega
      have hB := hBand.1
      rw [hj] at hB
      norm_num at hB
      linarith only [hKg,hB]
    have hRate := (resistance_budgets_on_real_band K (j.val+2) hKg
      (by linarith only [hBand.1]) (by linarith only [hBand.2])).2.2.1
    obtain ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,hOpen⟩ := hChart
    have hOld' : wpProbability G 0 (j.val+1+2) oldBad ≤ ENNReal.ofReal p :=
      hOld.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRate hCₙ))
    have hResult := hFibre g (n g) (j.val+1) hN B hs W R D o x realize
      hmR hLaw oldBad (E j o x) hE p h hp hh hOld' hOpen
    refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num)))
  simp_rw [original_marked_bad_count_eq_native_rejects A hc T (β g) _ _ Slices] at hBound
  refine ⟨hBound.1,hBound.2,?_⟩
  have hMarkov := meas_ge_le_lintegral_div (μ := wpProbability G g (n g)) hBound.1.aemeasurable
    (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  exact (by simpa only [div_one] using hMarkov : wpProbability G g (n g) {X | 1 ≤
    ∑ j, ((nativeRejectedCapCandidates A hc T (β g) _ X _ (F j) (E j)).card : ℝ≥0∞)} ≤ _).trans hBound.2

include MI in
/-- Pointwise-length version of the original (P.3) bound. -/
theorem exists_original_subcubic_marked_bad_mean_from_degree_one_opening (hn : DenseGrowth n)
    (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (t Cₙ : ℝ) (ht : 0 ≤ t) (hCₙ : 0 ≤ Cₙ)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let h := (denseCollapseCutoffs P g (n g)).2.2
      let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x)),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L j) →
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
          wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal
            (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val+2)
          (F j) (E j)).card : ℝ≥0∞)
      let bound := ENNReal.ofReal (4*t^2*(p+C/h^2)+(t^4/4)*
        (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4))
      Measurable B ∧ (∫⁻ X, B X ∂wpProbability G g (n g)) ≤ bound ∧
        wpProbability G g (n g) {X | 1 ≤ B X} ≤ bound := by
  obtain ⟨C,hC,hReady⟩ := exists_original_subcubic_marked_bad_mean_from_degree_one_opening_ae
    Slices T MI n hn hCollapse hsub t Cₙ ht hCₙ β hLabels
  refine ⟨C,hC,?_⟩
  filter_upwards [hReady] with g h
  dsimp only at h ⊢
  obtain ⟨F,hF,hBound⟩ := h
  refine ⟨F,hF,?_⟩
  intro E hm hi _hE hSource
  refine hBound E hm hi ?_
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow
    (capScoreRadius P g (n g) (j.val+2) t))] with x hx
  exact hSource j o x hx

/-- The paper's original subcubic numerical P.3 bound tends to zero.
Its opening defect uses the fourth marked moment at the actual saddle. -/
theorem original_subcubic_screen_mean_majorant_tendsto_zero (P : WP.PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (t Cₙ Cₒ : ℝ) :
    Tendsto (fun g =>
      let K := (denseCollapseCutoffs P g (n g)).1
      let H := (denseCollapseCutoffs P g (n g)).2.2
      let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
      ENNReal.ofReal (4*t^2*(p+Cₒ/H^2)+(t^4/4)*
        (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/
          denseS P g (n g)^4))) atTop (𝓝 0) := by
  let K g := (denseCollapseCutoffs P g (n g)).1
  let H g := (denseCollapseCutoffs P g (n g)).2.2
  obtain ⟨hK,_,_,hH,_⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub 1
  have hN : Tendsto (fun g => K g^(-1/6:ℝ)*Real.log (K g)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero.comp hK).congr'
    filter_upwards [hK.eventually_ge_atTop 1] with g hg
    change Real.log (K g)/(K g)^(1/6:ℝ) = _
    rw [show (-1/6:ℝ)= -(1/6) by ring, Real.rpow_neg (show 0 ≤ K g from zero_le_one.trans hg),
      div_eq_mul_inv, mul_comm]
  have hO : Tendsto (fun g => Cₒ / (H g)^2) atTop (𝓝 0) := by
    have hHi : Tendsto (fun g => (H g)⁻¹) atTop (𝓝 0) := hH.inv_tendsto_atTop
    simpa only [div_eq_mul_inv,← inv_pow,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (hHi.pow 2).const_mul Cₒ
  have hρ := (((hN.const_mul Cₙ).add hO).const_mul (4*t^2)).add
    ((subcubic_dense_fourth_opening_budget_zero P n hn hsub).const_mul (t^4/4))
  have h₀ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hρ
  simpa only [add_zero,mul_zero,ENNReal.ofReal_zero,Function.comp_def] using h₀

end WP.V5.DenseCapCount
