import Papers.WP.Proof.Probability.OriginalRadialPositiveBridge

/-! The exact real radial window, conditional on its whole earlier
original three-coordinate Wiener history and its terminal radius. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ω := RadialWienerCoordinates
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev P := radialWienerCoordinatesLaw

abbrev RadialWienerHistory (s : ℝ≥0) := Fin 3 → C(Iic s,ℝ)

private def history (s : ℝ≥0) (B : Ω) : RadialWienerHistory s :=
  fun i => wienerPast s (B i)

private theorem measurable_history (s : ℝ≥0) : Measurable (history s) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)

private def future (s : ℝ≥0) (B : Ω) : Ω := fun i => wienerFuture s (B i)

private theorem measurable_future (s : ℝ≥0) : Measurable (future s) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerFuture s).comp (measurable_pi_apply i)

private theorem measurable_historyEndpoint (s : ℝ≥0) :
    Measurable (radialWienerPastEndpoint (0:R3) s) := by
  unfold radialWienerPastEndpoint
  apply measurable_const.add
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i =>
    ((ContinuousMap.measurable_eval (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))

private theorem ae_radialWiener_history_pos (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ X ∂P.map (history s), radialWienerPastEndpoint 0 s X ≠ 0 := by
  let v := radialWienerPastEndpoint (0:R3) s
  have hv : Measurable v := measurable_historyEndpoint s
  apply (ae_map_iff (measurable_history s).aemeasurable
    (measurableSet_eq_fun hv measurable_const).compl).2
  have hAC : P.map (fun B => radialWiener B s) ≪ volume.restrict (Ioi (0:ℝ)) := by
    rw [original_radialWiener_entrance s hs]
    exact withDensity_absolutelyContinuous _ _
  have hPos : ∀ᵐ y ∂P.map (fun B => radialWiener B s), y ∈ Ioi (0:ℝ) :=
    hAC.ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_of_ae_map ((ContinuousMap.measurable_eval s).comp
    measurable_radialWiener).aemeasurable hPos] with B hB
  change v (history s B) ≠ 0
  apply norm_pos_iff.mp
  change 0 < ‖(0:R3)+originalWienerVector s B‖
  rw [zero_add]
  exact hB

/-- The full actual radial path in a compact gap following time s. -/
def radialWienerGap (s t : ℝ≥0) (B : Ω) : C(Iic t,ℝ) :=
  (radialWiener B).comp ⟨fun u : Iic t => s+u.val,by fun_prop⟩

private theorem shiftedRadius_original_at (s t : ℝ≥0) (B : Ω) :
    shiftedRadialWiener (radialWienerPastEndpoint 0 s (history s B)) (future s B) t =
      radialWiener B (s+t) := by
  change ‖((0:R3)+originalWienerVector s B)+originalWienerVector t (future s B)‖ =
    ‖originalWienerVector (s+t) B‖
  rw [zero_add]
  congr 1
  ext i
  change (B i s-B i 0)+((B i (s+t)-B i s)-(B i (s+0)-B i s)) =
    B i (s+t)-B i 0
  rw [add_zero]
  ring

private theorem radialWienerGap_eq_shifted (s t : ℝ≥0) (B : Ω) :
    radialWienerGap s t B =
      wienerPast t (shiftedRadialWiener (radialWienerPastEndpoint 0 s (history s B)) (future s B)) := by
  ext u
  exact (shiftedRadius_original_at s u.val B).symm

private def shiftedRead (t : ℝ≥0) (p : R3 × Ω) : ℝ × C(Iic t,ℝ) :=
  (shiftedRadialWiener p.1 p.2 t, wienerPast t (shiftedRadialWiener p.1 p.2))

private theorem measurable_shiftedRead (t : ℝ≥0) : Measurable (shiftedRead t) := by
  let f (p : R3 × Ω) := shiftedRadialWiener p.1 p.2
  have hf : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun p : R3 × Ω => ‖p.1+originalWienerVector u p.2‖)
    exact (measurable_fst.add ((measurable_originalWienerVector u).comp measurable_snd)).norm
  exact ((ContinuousMap.measurable_eval t).comp hf).prodMk ((measurable_wienerPast t).comp hf)

/-- Conditional on the original compact history and the actual radial
endpoint of the gap, the original radial gap is exactly a positive
one-dimensional bridge. The outer transition keeps the exact killed
radial weight. -/
theorem original_radialWiener_gap_positiveBridge_lintegral
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (φ : RadialWienerHistory s × (ℝ × C(Iic t,ℝ)) → ℝ≥0∞) (hφ : Measurable φ) :
    let C := W.map (wienerCompactBridge t)
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    (∫⁻ B, φ ((fun i => wienerPast s (B i)), radialWiener B (s+t),radialWienerGap s t B) ∂P) =
      ∫⁻ X, ∫⁻ y, (∫⁻ g, φ (X,y,attachScalarBridgeEndpoints t (x X) (y,g))
        ∂ProbabilityTheory.cond C (bridgeAboveZero t (x X) y))
        ∂(killedWienerEndpoint t (x X)).withDensity (fun y => ENNReal.ofReal (y/(x X)))
        ∂P.map (fun B i => wienerPast s (B i)) := by
  intro C x
  let A := history s
  let F := future s
  let V := radialWienerPastEndpoint (0:R3) s
  let J (B : Ω) := (A B,F B)
  let ψ (p : RadialWienerHistory s × Ω) := φ (p.1,shiftedRead t (V p.1,p.2))
  have hA : Measurable A := measurable_history s
  have hF : Measurable F := measurable_future s
  have hJ : Measurable J := hA.prodMk hF
  have hV : Measurable V := measurable_historyEndpoint s
  have hRead : Measurable (fun p : RadialWienerHistory s × Ω => (V p.1,p.2)) :=
    (hV.comp measurable_fst).prodMk measurable_snd
  have hShift : Measurable (fun p : RadialWienerHistory s × Ω => shiftedRead t (V p.1,p.2)) :=
    (measurable_shiftedRead t).comp hRead
  have hψ : Measurable ψ := hφ.comp (measurable_fst.prodMk hShift)
  have hJlaw : P.map J = (P.map A).prod P := original_radialWiener_past_future s
  calc
    _ = ∫⁻ B, ψ (J B) ∂P := by
      apply lintegral_congr
      intro B
      change φ (A B, radialWiener B (s+t),radialWienerGap s t B) =
        φ (A B, shiftedRadialWiener (V (A B)) (F B) t,
          wienerPast t (shiftedRadialWiener (V (A B)) (F B)))
      have hEnd : shiftedRadialWiener (V (A B)) (F B) t = radialWiener B (s+t) :=
        shiftedRadius_original_at s t B
      have hGap : radialWienerGap s t B =
          wienerPast t (shiftedRadialWiener (V (A B)) (F B)) := radialWienerGap_eq_shifted s t B
      rw [hEnd,hGap]
    _ = ∫⁻ p, ψ p ∂(P.map A).prod P := by
      rw [← hJlaw]
      exact (lintegral_map hψ hJ).symm
    _ = ∫⁻ X, ∫⁻ B, ψ (X,B) ∂P ∂P.map A := lintegral_prod _ hψ.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_radialWiener_history_pos s hs] with X hX
      let test (u : ℝ × C(Iic t,ℝ)) := φ (X,u)
      have hTest : Measurable test := hφ.comp (measurable_const.prodMk measurable_id)
      exact shiftedRadialWiener_endpoint_positiveBridge_lintegral (V X) hX t ht test hTest


/-- The transition mass into a terminal radial ball for the actual shifted
three-coordinate path. -/
def shiftedRadialTerminalBallMass (t : ℝ≥0) (r : ℝ) (v : R3) : ℝ≥0∞ :=
  P {B | shiftedRadialWiener v B t < r}

theorem measurable_shiftedRadialTerminalBallMass (t : ℝ≥0) (r : ℝ) :
    Measurable (shiftedRadialTerminalBallMass t r) := by
  have h := (measurable_shiftedRead t).fst
  exact measurable_measure_prodMk_left (h measurableSet_Iio)

/-- Restricting the original radial endpoint to a ball reweights the actual
past history by the remaining radial transition mass. -/
theorem original_radialWiener_history_terminalBall_lintegral (s t : ℝ≥0) (r : ℝ)
    (φ : RadialWienerHistory s → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B in {B | radialWiener B (s+t) < r}, φ (fun i => wienerPast s (B i)) ∂P) =
      ∫⁻ X, φ X * shiftedRadialTerminalBallMass t r (radialWienerPastEndpoint 0 s X)
        ∂P.map (fun B i => wienerPast s (B i)) := by
  let A := history s
  let F := future s
  let V := radialWienerPastEndpoint (0:R3) s
  let J (B : Ω) := (A B,F B)
  let E : Set Ω := {B | radialWiener B (s+t) < r}
  let S : Set (RadialWienerHistory s × Ω) := {p | shiftedRadialWiener (V p.1) p.2 t < r}
  let ψ (p : RadialWienerHistory s × Ω) := S.indicator (fun p => φ p.1) p
  have hA : Measurable A := measurable_history s
  have hJ : Measurable J := hA.prodMk (measurable_future s)
  have hE : MeasurableSet E := ((ContinuousMap.measurable_eval (s+t)).comp
    measurable_radialWiener) measurableSet_Iio
  have hRead : Measurable (fun p : RadialWienerHistory s × Ω => (V p.1,p.2)) :=
    ((measurable_historyEndpoint s).comp measurable_fst).prodMk measurable_snd
  have hS : MeasurableSet S := ((measurable_shiftedRead t).fst.comp hRead) measurableSet_Iio
  have hψ : Measurable ψ := (hφ.comp measurable_fst).indicator hS
  have hJlaw : P.map J = (P.map A).prod P := original_radialWiener_past_future s
  calc
    _ = ∫⁻ B, ψ (J B) ∂P := by
      change (∫⁻ B in E, φ (A B) ∂P) = _
      rw [← lintegral_indicator hE]
      apply lintegral_congr
      intro B
      have hEvent : B ∈ E ↔ J B ∈ S := by
        change radialWiener B (s+t) < r ↔ shiftedRadialWiener (V (A B)) (F B) t < r
        rw [shiftedRadius_original_at s t B]
      change E.indicator (fun B => φ (A B)) B = S.indicator (fun p => φ p.1) (J B)
      by_cases hB : B ∈ E
      · rw [indicator_of_mem hB,indicator_of_mem (hEvent.mp hB)]
      · rw [indicator_of_notMem hB,indicator_of_notMem (mt hEvent.mpr hB)]
    _ = ∫⁻ p, ψ p ∂(P.map A).prod P := by
      rw [← hJlaw]
      exact (lintegral_map hψ hJ).symm
    _ = _ := by
      rw [lintegral_prod _ hψ.aemeasurable]
      apply lintegral_congr
      intro X
      have hX : MeasurableSet {B | shiftedRadialWiener (V X) B t < r} :=
        ((ContinuousMap.measurable_eval t).comp (measurable_shiftedRadialWiener _)) measurableSet_Iio
      change (∫⁻ B, S.indicator (fun p => φ p.1) (X,B) ∂P) =
        φ X * P {B | shiftedRadialWiener (V X) B t < r}
      rw [show (fun B => S.indicator (fun p => φ p.1) (X,B)) =
        {B | shiftedRadialWiener (V X) B t < r}.indicator (fun _ => φ X) by rfl,
        lintegral_indicator_const hX]


/-- A fixed representative of a radial starting height on one vector axis. -/
def radialWienerStartOnAxis (y : ℝ) : R3 := y • PiLp.single 2 (0 : Fin 3) (1:ℝ)

theorem continuous_radialWienerStartOnAxis : Continuous radialWienerStartOnAxis :=
  continuous_id.smul continuous_const

@[simp] theorem norm_radialWienerStartOnAxis (y : ℝ) :
    ‖radialWienerStartOnAxis y‖ = |y| := by
  simp [radialWienerStartOnAxis,norm_smul,Real.norm_eq_abs]

/-- The original compact radial continuation depends on its starting
vector through its radial height. -/
theorem shiftedRadialWiener_compactLaw_norm (v w : R3) (h : ‖v‖ = ‖w‖) (t : ℝ≥0) :
    P.map (fun B => wienerPast t (shiftedRadialWiener v B)) =
      P.map (fun B => wienerPast t (shiftedRadialWiener w B)) := by
  by_cases hv : v = 0
  · have hw : w = 0 := norm_eq_zero.mp (h.symm.trans (by simp [hv]))
    rw [hv,hw]
  · have hw : w ≠ 0 := norm_pos_iff.mp (h ▸ norm_pos_iff.mpr hv)
    rw [shifted_radialWiener_compactPathLaw v hv,shifted_radialWiener_compactPathLaw w hw,h]

/-- From the original sample after time s, the compact radial continuation
given the full original vector past has the canonical radial law based
only on the physical current height. -/
theorem original_radialWiener_history_continuation_lintegral (s t : ℝ≥0)
    (φ : RadialWienerHistory s × C(Iic t,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    (∫⁻ B, φ ((fun i => wienerPast s (B i)),radialWienerGap s t B) ∂P) =
      ∫⁻ X, ∫⁻ B, φ (X,wienerPast t (shiftedRadialWiener (radialWienerStartOnAxis (x X)) B))
        ∂P ∂P.map (fun B i => wienerPast s (B i)) := by
  intro x
  let A := history s
  let F := future s
  let V := radialWienerPastEndpoint (0:R3) s
  let J (B : Ω) := (A B,F B)
  let ψ (p : RadialWienerHistory s × Ω) := φ (p.1,(shiftedRead t (V p.1,p.2)).2)
  have hA : Measurable A := measurable_history s
  have hJ : Measurable J := hA.prodMk (measurable_future s)
  have hRead : Measurable (fun p : RadialWienerHistory s × Ω => (V p.1,p.2)) :=
    ((measurable_historyEndpoint s).comp measurable_fst).prodMk measurable_snd
  have hψ : Measurable ψ :=
    hφ.comp (measurable_fst.prodMk ((measurable_shiftedRead t).snd.comp hRead))
  have hJlaw : P.map J = (P.map A).prod P := original_radialWiener_past_future s
  calc
    _ = ∫⁻ B, ψ (J B) ∂P := by
      apply lintegral_congr
      intro B
      change φ (A B,radialWienerGap s t B) = φ (A B,wienerPast t (shiftedRadialWiener (V (A B)) (F B)))
      rw [radialWienerGap_eq_shifted s t B]
    _ = ∫⁻ p, ψ p ∂(P.map A).prod P := by
      rw [← hJlaw]
      exact (lintegral_map hψ hJ).symm
    _ = ∫⁻ X, ∫⁻ B, ψ (X,B) ∂P ∂P.map A := lintegral_prod _ hψ.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro X
      let q (g : C(Iic t,ℝ)) := φ (X,g)
      have hq : Measurable q := hφ.comp (measurable_const.prodMk measurable_id)
      let v := V X
      let w := radialWienerStartOnAxis (x X)
      have hNorm : ‖v‖ = ‖w‖ := by
        change ‖v‖ = ‖radialWienerStartOnAxis ‖v‖‖
        rw [norm_radialWienerStartOnAxis,abs_of_nonneg (norm_nonneg _)]
      have hF (a : R3) : Measurable (fun B => wienerPast t (shiftedRadialWiener a B)) :=
        (measurable_wienerPast t).comp (measurable_shiftedRadialWiener a)
      change (∫⁻ B, q (wienerPast t (shiftedRadialWiener v B)) ∂P) =
        ∫⁻ B, q (wienerPast t (shiftedRadialWiener w B)) ∂P
      rw [← lintegral_map hq (hF v), ← lintegral_map hq (hF w),shiftedRadialWiener_compactLaw_norm v w hNorm]

end WP.Probability.Wiener
