import Papers.WP.Proof.Probability.OriginalRadialTerminalBall
import Papers.WP.Proof.Probability.OriginalWienerTerminalPinning
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The exact heat reweighting of every compact prefix of the original
three-coordinate pinned radial bridge. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

private def prefixTime (s t : ℝ≥0) : C(Iic s,Iic (s+t)) :=
  ⟨fun u => ⟨u.val, u.property.trans (le_add_of_nonneg_right t.prop)⟩,by fun_prop⟩

/-- Read the unaltered compact path up to a prescribed earlier time. -/
def restrictRadialPrefix (s t : ℝ≥0) (g : C(Iic (s+t),ℝ)) : C(Iic s,ℝ) :=
  g.comp (prefixTime s t)

theorem continuous_restrictRadialPrefix (s t : ℝ≥0) : Continuous (restrictRadialPrefix s t) := by
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  let _ : CompactSpace (Iic (s+t)) := compact_wienerTime (s+t)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk ((prefixTime s t).continuous.comp continuous_snd))

/-- Read the original anchored radius from the entire vector history. -/
def historyRadialReadout (s : ℝ≥0) (X : RadialWienerHistory s) : C(Iic s,ℝ) :=
  ⟨fun u => ‖(toLp 2 (fun i : Fin 3 => X i u - X i ⟨0,mem_Iic.mpr zero_le⟩) :
    EuclideanSpace ℝ (Fin 3))‖, by
    apply Continuous.norm
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun i => (X i).continuous.sub continuous_const⟩

theorem measurable_historyRadialReadout (s : ℝ≥0) :
    Measurable (historyRadialReadout s) := by
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun X : RadialWienerHistory s => ‖(toLp 2
    (fun i : Fin 3 => X i u-X i ⟨0,mem_Iic.mpr zero_le⟩) : EuclideanSpace ℝ (Fin 3))‖)
  apply Measurable.norm
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i =>
    ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))

private theorem wienerTerminalBallConditioned_eq_cond_radial (T : ℝ≥0) (hT : 0 < T)
    (r : ℝ) (hr : 0 < r) :
    (wienerTerminalBallConditioned T hT r hr).toMeasure =
      ProbabilityTheory.cond P {B | radialWiener B T < r} := by
  let E := wienerTerminalVector T ⁻¹' Metric.ball (0 : WienerTerminalVector) r
  let F : Set Ω := {B | radialWiener B T < r}
  have hEF : E =ᵐ[P] F := by
    filter_upwards [ae_radialWiener_eq_norm] with B hB
    change (wienerTerminalVector T B ∈ Metric.ball (0 : WienerTerminalVector) r) =
      (radialWiener B T < r)
    rw [Metric.mem_ball,dist_zero_right]
    exact congrArg (fun x : ℝ => x < r) (hB T).symm
  change ProbabilityTheory.cond P E = ProbabilityTheory.cond P F
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr hEF,Measure.restrict_congr_set hEF]

private theorem originalVector_ae_ne_zero (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ B ∂P, originalWienerVector s B ≠ 0 := by
  have hm : Measurable (fun B => radialWiener B s) :=
    (ContinuousMap.measurable_eval s).comp measurable_radialWiener
  have hAC : P.map (fun B => radialWiener B s) ≪ volume.restrict (Ioi (0:ℝ)) := by
    rw [original_radialWiener_entrance s hs]
    exact withDensity_absolutelyContinuous _ _
  have hPos : ∀ᵐ y ∂P.map (fun B => radialWiener B s), y ∈ Ioi (0:ℝ) :=
    hAC.ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_of_ae_map hm.aemeasurable hPos] with B hB
  exact norm_pos_iff.mp hB

private theorem lintegral_conditioned_prefix
    (s t : ℝ≥0) (hT : 0 < s+t) (r : ℝ) (hr : 0 < r)
    (f : C(Iic s,ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let E : Set Ω := {B | radialWiener B (s+t) < r}
    let Q := (wienerTerminalBallConditioned (s+t) hT r hr).toMeasure
    P E * (∫⁻ B, f (restrictRadialPrefix s t (wienerCompactRadius (s+t) B)) ∂Q) =
      ∫⁻ B, f (wienerPast s (radialWiener B)) *
        shiftedRadialTerminalBallMass t r (originalWienerVector s B) ∂P := by
  intro E Q
  let A (B : Ω) (i : Fin 3) := wienerPast s (B i)
  let H := historyRadialReadout s
  have hA : Measurable A := measurable_pi_iff.mpr fun i =>
    (measurable_wienerPast s).comp (measurable_pi_apply i)
  have hH : Measurable H := measurable_historyRadialReadout s
  have hQ : Q = ProbabilityTheory.cond P E :=
    wienerTerminalBallConditioned_eq_cond_radial (s+t) hT r hr
  have hAC : Q ≪ P := hQ.symm ▸ cond_absolutelyContinuous
  have hPath : ∀ᵐ B ∂P, restrictRadialPrefix s t (wienerCompactRadius (s+t) B) =
      wienerPast s (radialWiener B) := by
    filter_upwards [ae_radialWiener_eq_norm] with B hB
    apply ContinuousMap.ext
    intro u
    change wienerCompactRadius (s+t) B (prefixTime s t u) = radialWiener B u.val
    rw [wienerCompactRadius_apply]
    exact (hB u.val).symm
  have hIntegrals :
      (∫⁻ B, f (restrictRadialPrefix s t (wienerCompactRadius (s+t) B)) ∂Q) =
        ∫⁻ B, f (wienerPast s (radialWiener B)) ∂Q :=
    lintegral_congr_ae ((show ∀ᵐ B ∂Q, restrictRadialPrefix s t
      (wienerCompactRadius (s+t) B) = wienerPast s (radialWiener B) from hAC.ae_le hPath).mono
      fun _ h => congrArg f h)
  have hEnonzero : P E ≠ 0 := by
    intro hZero
    have hOne : Q univ = 1 := (wienerTerminalBallConditioned (s+t) hT r hr).2.measure_univ
    rw [hQ,ProbabilityTheory.cond,Measure.restrict_eq_zero.mpr hZero,smul_zero] at hOne
    simp at hOne
  have hMarkov := original_radialWiener_history_terminalBall_lintegral s t r (f ∘ H) (hf.comp hH)
  have hΦ : Measurable (fun X => f (H X) *
      shiftedRadialTerminalBallMass t r (radialWienerPastEndpoint 0 s X)) := by
    refine (hf.comp hH).mul ((measurable_shiftedRadialTerminalBallMass t r).comp ?_)
    unfold radialWienerPastEndpoint
    apply measurable_const.add
    apply (PiLp.continuous_toLp _ _).measurable.comp
    exact measurable_pi_iff.mpr fun i =>
      ((ContinuousMap.measurable_eval (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))
  change (∫⁻ B in E, f (H (A B)) ∂P) = ∫⁻ X, f (H X) *
    shiftedRadialTerminalBallMass t r (radialWienerPastEndpoint 0 s X) ∂P.map A at hMarkov
  rw [lintegral_map hΦ hA] at hMarkov
  have hHist (B : Ω) : H (A B) = wienerPast s (radialWiener B) := rfl
  have hEndpoint (B : Ω) : radialWienerPastEndpoint 0 s (A B) = originalWienerVector s B := by
    change 0 + originalWienerVector s B = originalWienerVector s B
    rw [zero_add]
  simp only [hHist,hEndpoint] at hMarkov
  rw [hIntegrals,hQ,ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel hEnonzero (measure_ne_top P E),one_mul]
  exact hMarkov

/-- Heat value at the zero terminal radius, after dividing out the
quadratic entrance mass. -/
def radialPinningHeat (T : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal x T 0)

private theorem boundedNNRealTest_bound {K : Type*} [TopologicalSpace K] (f : K →ᵇ ℝ≥0) :
    ∃ c : ℝ≥0, ∀ x, f x ≤ c := by
  let z := BoundedContinuousFunction.const K (0:ℝ≥0)
  have hd (u : ℝ≥0) : nndist u 0 = u := by
    apply NNReal.eq
    change dist (u:ℝ) 0 = (u:ℝ)
    rw [dist_zero_right,Real.norm_eq_abs]
    exact abs_of_nonneg u.prop
  refine ⟨nndist f z, fun x => ?_⟩
  have h := BoundedContinuousFunction.nndist_coe_le_nndist (f := f) (g := z) x
  simpa only [z,BoundedContinuousFunction.const_apply,hd] using h

/-- For every bounded continuous test of the actual pinned prefix, the
exact endpoint-zero heat kernel gives its original radial expectation. -/
theorem original_pinnedRadial_prefix_heat_lintegral (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (f : C(Iic s,ℝ) →ᵇ ℝ≥0) :
    radialPinningHeat (s+t) 0 *
      (∫⁻ B, (f (restrictRadialPrefix s t (wienerCompactPinnedRadius (s+t) B)) : ℝ≥0∞) ∂P) =
    ∫⁻ B, radialPinningHeat t (radialWiener B s) *
      (f (wienerPast s (radialWiener B)) : ℝ≥0∞) ∂P := by
  let T := s+t
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  let r (n : ℕ) := (1:ℝ)/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hT : 0 < T := add_pos hs ht
  let Q (n : ℕ) := wienerTerminalBallConditioned T hT (r n) (hr n)
  let E (n : ℕ) : Set Ω := {B | radialWiener B T < r n}
  let A (n : ℕ) := (radialTerminalBallReferenceMass (r n))⁻¹ * P (E n)
  let F (n : ℕ) (B : Ω) := (radialTerminalBallReferenceMass (r n))⁻¹ *
    shiftedRadialTerminalBallMass t (r n) (originalWienerVector s B)
  let F₀ (B : Ω) := radialPinningHeat t (radialWiener B s)
  let D (B : Ω) := (f (wienerPast s (radialWiener B)) : ℝ≥0∞)
  let C := ENNReal.ofReal ((2/(t:ℝ))*(Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹)
  let g := f.compContinuous ⟨restrictRadialPrefix s t,continuous_restrictRadialPrefix s t⟩
  have hV := measurable_originalWienerVector s
  have hD : Measurable D := (ENNReal.continuous_coe.comp f.continuous).measurable.comp
    ((measurable_wienerPast s).comp measurable_radialWiener)
  have hF (n : ℕ) : Measurable (F n) := measurable_const.mul
    ((measurable_shiftedRadialTerminalBallMass t (r n)).comp hV)
  obtain ⟨cf,hcf⟩ := boundedNNRealTest_bound f
  have hDom (n : ℕ) : ∀ᵐ B ∂P, F n B * D B ≤ C * (cf : ℝ≥0∞) := by
    filter_upwards [originalVector_ae_ne_zero s hs] with B hB
    have hBnd := shiftedRadialTerminalBallMass_normalized_le t ht
      (originalWienerVector s B) hB (r n) (hr n)
    exact mul_le_mul' hBnd (ENNReal.coe_le_coe.mpr (hcf _))
  have hConv : ∀ᵐ B ∂P, Tendsto (fun n => F n B * D B) atTop (𝓝 (F₀ B * D B)) := by
    filter_upwards [originalVector_ae_ne_zero s hs] with B hB
    have h := tendsto_shiftedRadialTerminalBallMass_normalized t ht
      (originalWienerVector s B) hB r hr hrLim
    exact ENNReal.Tendsto.mul_const h (.inr ENNReal.coe_ne_top)
  have hIntegral := tendsto_lintegral_of_dominated_convergence
    (μ := P) (fun _ => C * (cf : ℝ≥0∞)) (fun n => (hF n).mul hD)
      hDom (by rw [lintegral_const,measure_univ,mul_one]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hConv
  have hA : Tendsto A atTop (𝓝 (radialPinningHeat T 0)) :=
    tendsto_radialEntranceBallMass_normalized T hT r hr hrLim
  have hWeak := tendsto_wienerCompactRadius_terminalPinning T hT r hr hrLim
  have hG := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hWeak) g
  let I (n : ℕ) := ∫⁻ B, (g (wienerCompactRadius T B) : ℝ≥0∞) ∂(Q n).toMeasure
  let I₀ := ∫⁻ B, (g (wienerCompactPinnedRadius T B) : ℝ≥0∞) ∂P
  have hg : Measurable (fun p => (g p : ℝ≥0∞)) := (ENNReal.continuous_coe.comp g.continuous).measurable
  have hI : Tendsto I atTop (𝓝 I₀) := by
    change Tendsto (fun n => ∫⁻ p, (g p : ℝ≥0∞) ∂(Q n).toMeasure.map (wienerCompactRadius T))
      atTop (𝓝 (∫⁻ p, (g p : ℝ≥0∞) ∂P.map (wienerCompactPinnedRadius T))) at hG
    have hLeft (n : ℕ) : (∫⁻ p, (g p : ℝ≥0∞) ∂(Q n).toMeasure.map (wienerCompactRadius T)) = I n :=
      lintegral_map hg (measurable_wienerCompactRadius T)
    have hRight : (∫⁻ p, (g p : ℝ≥0∞) ∂P.map (wienerCompactPinnedRadius T)) = I₀ :=
      lintegral_map hg (measurable_wienerCompactPinnedRadius T)
    simpa only [hLeft,hRight] using hG
  have hI₀Fin : I₀ ≠ ∞ := by
    obtain ⟨cg,hcg⟩ := boundedNNRealTest_bound g
    have hb : I₀ ≤ (cg : ℝ≥0∞) := calc
      _ ≤ ∫⁻ _B, (cg : ℝ≥0∞) ∂P := lintegral_mono fun _ => ENNReal.coe_le_coe.mpr (hcg _)
      _ = _ := by simp
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  have hProduct := ENNReal.Tendsto.mul hA (.inr hI₀Fin) hI (.inr ENNReal.ofReal_ne_top)
  have hEq (n : ℕ) : A n * I n = ∫⁻ B, F n B * D B ∂P := by
    have h := lintegral_conditioned_prefix s t hT (r n) (hr n)
      (fun p => (f p : ℝ≥0∞)) (ENNReal.continuous_coe.comp f.continuous).measurable
    change P (E n) * I n =
      ∫⁻ B, D B * shiftedRadialTerminalBallMass t (r n) (originalWienerVector s B) ∂P at h
    have hMul : Measurable (fun B => D B * shiftedRadialTerminalBallMass t (r n) (originalWienerVector s B)) :=
      hD.mul ((measurable_shiftedRadialTerminalBallMass t (r n)).comp hV)
    unfold A
    rw [mul_assoc,h,← lintegral_const_mul _ hMul]
    apply lintegral_congr
    intro B
    unfold F
    ac_rfl
  have hProduct' : Tendsto (fun n => ∫⁻ B, F n B * D B ∂P) atTop
      (𝓝 (radialPinningHeat T 0 * I₀)) := hProduct.congr hEq
  exact tendsto_nhds_unique hProduct' hIntegral


theorem measurable_radialPinningHeat (T : ℝ≥0) : Measurable (radialPinningHeat T) :=
  ENNReal.continuous_ofReal.measurable.comp (by unfold gaussianPDFReal; fun_prop)

/-- Before the final time, the entire actual pinned radial path has the
explicit endpoint heat density with respect to the original BES(3)
prefix. The measure identity holds on all Borel path tests. -/
theorem original_pinnedRadial_prefix_law (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    P.map (fun B => restrictRadialPrefix s t (wienerCompactPinnedRadius (s+t) B)) =
      (P.map (fun B => wienerPast s (radialWiener B))).withDensity (fun g =>
        (radialPinningHeat (s+t) 0)⁻¹ * radialPinningHeat t (g ⟨s,mem_Iic.mpr le_rfl⟩)) := by
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  let F (B : Ω) := restrictRadialPrefix s t (wienerCompactPinnedRadius (s+t) B)
  let G (B : Ω) := wienerPast s (radialWiener B)
  let M := radialPinningHeat (s+t) 0
  let H (g : C(Iic s,ℝ)) := radialPinningHeat t (g ⟨s,mem_Iic.mpr le_rfl⟩)
  let μ := P.map F
  let ν := (P.map G).withDensity (fun g => M⁻¹ * H g)
  have hF : Measurable F := (continuous_restrictRadialPrefix s t).measurable.comp
    (measurable_wienerCompactPinnedRadius (s+t))
  have hG : Measurable G := (measurable_wienerPast s).comp measurable_radialWiener
  have hH : Measurable H := (measurable_radialPinningHeat t).comp (ContinuousMap.measurable_eval _)
  have hT : 0 < s+t := add_pos hs ht
  have hMpos : 0 < M := ENNReal.ofReal_pos.mpr
    (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hT.ne'))
  have hMtop : M ≠ ∞ := ENNReal.ofReal_ne_top
  have hI (f : C(Iic s,ℝ) →ᵇ ℝ≥0) : (∫⁻ g, (f g : ℝ≥0∞) ∂μ) =
      ∫⁻ g, (f g : ℝ≥0∞) ∂ν := by
    have hf : Measurable (fun g => (f g : ℝ≥0∞)) := (ENNReal.continuous_coe.comp f.continuous).measurable
    have hWeight : Measurable (fun g => M⁻¹ * H g) := measurable_const.mul hH
    have hIntegrand : Measurable (fun g => (M⁻¹ * H g) * (f g : ℝ≥0∞)) := hWeight.mul hf
    unfold μ ν
    rw [lintegral_map hf hF,lintegral_withDensity_eq_lintegral_mul _ hWeight hf]
    change (∫⁻ B, (f (F B) : ℝ≥0∞) ∂P) = ∫⁻ g, (M⁻¹ * H g) * (f g : ℝ≥0∞) ∂P.map G
    rw [lintegral_map hIntegrand hG]
    have h := original_pinnedRadial_prefix_heat_lintegral s t hs ht f
    change M * (∫⁻ B, (f (F B) : ℝ≥0∞) ∂P) = ∫⁻ B, H (G B) * (f (G B) : ℝ≥0∞) ∂P at h
    change (∫⁻ B, (f (F B) : ℝ≥0∞) ∂P) = ∫⁻ B, (M⁻¹*H (G B)) * (f (G B) : ℝ≥0∞) ∂P
    have hm : Measurable (fun B => H (G B) * (f (G B) : ℝ≥0∞)) :=
      (hH.comp hG).mul (hf.comp hG)
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ hm, ← h, ← mul_assoc,
      ENNReal.inv_mul_cancel hMpos.ne' hMtop, one_mul]
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hMass : ν univ = 1 := by
    have h := hI (BoundedContinuousFunction.const (C(Iic s,ℝ)) 1)
    simpa only [BoundedContinuousFunction.const_apply,ENNReal.coe_one,lintegral_const,mul_one,one_mul,measure_univ]
      using h.symm
  let _ : IsFiniteMeasure ν := ⟨by rw [hMass]; exact ENNReal.one_lt_top⟩
  change μ = ν
  exact congrArg FiniteMeasure.toMeasure (FiniteMeasure.ext_of_forall_lintegral_eq
    (μ := ⟨μ,inferInstance⟩) (ν := ⟨ν,inferInstance⟩) hI)


/-- Read the compact middle path from a prefix ending at the gap endpoint. -/
def compactRadialGap (s t : ℝ≥0) (g : C(Iic (s+t),ℝ)) : C(Iic t,ℝ) :=
  g.comp ⟨fun u => ⟨s+u.val,mem_Iic.mpr (add_le_add le_rfl u.property)⟩,by fun_prop⟩

theorem measurable_compactRadialGap (s t : ℝ≥0) : Measurable (compactRadialGap s t) := by
  let _ : CompactSpace (Iic t) := compact_wienerTime t
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun g : C(Iic (s+t),ℝ) => g ⟨s+u.val,mem_Iic.mpr (add_le_add le_rfl u.property)⟩)
  exact ContinuousMap.measurable_eval _

/-- In the actual finite pinned radius, the compact middle segment given
the full earlier radius and its own terminal height has the exact
one-dimensional positive bridge law. -/
theorem original_pinnedRadial_gap_positiveBridge_lintegral (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (φ : C(Iic s,ℝ) × (ℝ × C(Iic t,ℝ)) → ℝ≥0∞) (hφ : Measurable φ) :
    let C := standardWienerPathLaw.toMeasure.map (wienerCompactBridge t)
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    let H (y : ℝ) := (radialPinningHeat (s+t+u) 0)⁻¹ * radialPinningHeat u y
    let F (B : Ω) := restrictRadialPrefix (s+t) u (wienerCompactPinnedRadius (s+t+u) B)
    (∫⁻ B, φ (restrictRadialPrefix s t (F B), F B ⟨s+t,mem_Iic.mpr le_rfl⟩,
      compactRadialGap s t (F B)) ∂P) =
      ∫⁻ X, ∫⁻ y, (∫⁻ g, H y * φ (historyRadialReadout s X,y,
        attachScalarBridgeEndpoints t (x X) (y,g)) ∂ProbabilityTheory.cond C (bridgeAboveZero t (x X) y))
        ∂(killedWienerEndpoint t (x X)).withDensity (fun y => ENNReal.ofReal (y/(x X)))
        ∂P.map (fun B i => wienerPast s (B i)) := by
  intro C x H F
  let E (g : C(Iic (s+t),ℝ)) := g ⟨s+t,mem_Iic.mpr le_rfl⟩
  let Q (g : C(Iic (s+t),ℝ)) := φ (restrictRadialPrefix s t g,E g,compactRadialGap s t g)
  let Φ (p : RadialWienerHistory s × (ℝ × C(Iic t,ℝ))) :=
    H p.2.1 * φ (historyRadialReadout s p.1,p.2)
  let G (B : Ω) := wienerPast (s+t) (radialWiener B)
  have hH : Measurable H := measurable_const.mul (measurable_radialPinningHeat u)
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hQ : Measurable Q := hφ.comp ((continuous_restrictRadialPrefix s t).measurable.prodMk
    (hE.prodMk (measurable_compactRadialGap s t)))
  have hΦ : Measurable Φ := (hH.comp measurable_snd.fst).mul (hφ.comp
    (((measurable_historyRadialReadout s).comp measurable_fst).prodMk measurable_snd))
  have hG : Measurable G := (measurable_wienerPast (s+t)).comp measurable_radialWiener
  have hF : Measurable F := (continuous_restrictRadialPrefix (s+t) u).measurable.comp
    (measurable_wienerCompactPinnedRadius (s+t+u))
  have hLaw := original_pinnedRadial_prefix_law (s+t) u (add_pos hs ht) hu
  change P.map F = (P.map G).withDensity (H ∘ E) at hLaw
  change (∫⁻ B, Q (F B) ∂P) = _
  rw [← lintegral_map hQ hF, hLaw, lintegral_withDensity_eq_lintegral_mul _ (hH.comp hE) hQ,
    lintegral_map ((hH.comp hE).mul hQ) hG]
  exact original_radialWiener_gap_positiveBridge_lintegral s t hs ht Φ hΦ

end WP.Probability.Wiener
