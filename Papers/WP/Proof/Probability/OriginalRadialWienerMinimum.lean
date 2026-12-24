import Papers.WP.Proof.Probability.OriginalRadialWienerPathLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WienerAncestorLowWindows

/-! The future minimum of the literal Wiener radius started away from
the origin has the uniform law from the CLG two-tail calculation. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter WithLp MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal Topology

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev P := radialWienerCoordinatesLaw
private abbrev W := standardWienerPathLaw.toMeasure

private theorem killedEndpoint_univ (T : ℝ≥0) (a : ℝ) :
    killedWienerEndpoint T a univ = W (wienerAboveBarrier T a) := by
  have h := killedWienerEndpoint_lintegral T a (fun _ => 1) measurable_const
  simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using h

private theorem ae_killedEndpoint_nonneg (T : ℝ≥0) (hT : 0 < T) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᵐ y ∂killedWienerEndpoint T a, 0 ≤ y := by
  rw [killedWienerEndpoint_eq_withDensity T hT a ha]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)

private theorem killedEndpoint_integrable_id (T : ℝ≥0) (a : ℝ) :
    Integrable (fun y : ℝ => y) (killedWienerEndpoint T a) := by
  have hGauss : W.map (fun B : WienerPath => a+B T) = gaussianReal a T := by
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval T
    have hg : Measurable (fun y : ℝ => a+y) := measurable_const.add measurable_id
    rw [show (fun B : WienerPath => a+B T) = (fun y : ℝ => a+y) ∘ (fun B : WienerPath => B T) by rfl,
      ← Measure.map_map hg (ContinuousMap.measurable_eval T), h.map_eq]
    simpa using (gaussianReal_map_const_add (μ := (0:ℝ)) (v := T) a)
  apply (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1 (μ := a) (v := T))).mono_measure
  rw [← hGauss]
  unfold killedWienerEndpoint
  exact Measure.map_mono Measure.restrict_le_self
    (measurable_const.add (ContinuousMap.measurable_eval T))

private theorem killedEndpoint_weight (T : ℝ≥0) (hT : 0 < T)
    (x z : ℝ) (hx : 0 < x) (hz : 0 ≤ z) (hzx : z ≤ x) :
    (∫⁻ y, ENNReal.ofReal ((z+y)/x) ∂killedWienerEndpoint T (x-z)) =
      ENNReal.ofReal ((x-z)/x) +
        ENNReal.ofReal (z/x) * W (wienerAboveBarrier T (x-z)) := by
  let K := killedWienerEndpoint T (x-z)
  have ha : 0 ≤ x-z := sub_nonneg.mpr hzx
  have hNonneg := ae_killedEndpoint_nonneg T hT (x-z) ha
  have hi := killedEndpoint_integrable_id T (x-z)
  have hMean : (∫⁻ y, ENNReal.ofReal (y/x) ∂K) = ENNReal.ofReal ((x-z)/x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const x)
      (hNonneg.mono fun y hy => div_nonneg hy hx.le), integral_div,
      integral_id_killedWienerEndpoint T hT (x-z) ha]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (y/x) + ENNReal.ofReal (z/x) ∂K := by
      apply lintegral_congr_ae
      filter_upwards [hNonneg] with y hy
      rw [← ENNReal.ofReal_add (div_nonneg hy hx.le) (div_nonneg hz hx.le)]
      congr 1
      ring
    _ = _ := by
      rw [lintegral_add_left (by fun_prop), hMean, lintegral_const, killedEndpoint_univ]

private def radialAbove (v : R3) (T : ℝ≥0) (z : ℝ) : Set RadialWienerCoordinates :=
  {B | ∀ t : ℝ≥0, t ≤ T → z ≤ shiftedRadialWiener v B t}

private def compactAbove (T : ℝ≥0) (z : ℝ) : Set C(Iic T, ℝ) :=
  {B | ∀ t, z ≤ B t}

private theorem measurableSet_compactAbove (T : ℝ≥0) (z : ℝ) :
    MeasurableSet (compactAbove T z) := by
  rw [show compactAbove T z = ⋂ t : Iic T, {B : C(Iic T, ℝ) | z ≤ B t} by
    ext p; simp [compactAbove]]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

private theorem radialAbove_apply (v : R3) (hv : v ≠ 0) (T : ℝ≥0)
    (z : ℝ) (hz : 0 ≤ z) :
    P (radialAbove v T z) =
      ∫⁻ B in wienerAboveBarrier T (‖v‖-z), ENNReal.ofReal ((‖v‖+B T)/‖v‖) ∂W := by
  let A := compactAbove T z
  have hA := measurableSet_compactAbove T z
  have hR : Measurable (fun B => wienerPast T (shiftedRadialWiener v B)) :=
    (measurable_wienerPast T).comp (measurable_shiftedRadialWiener v)
  have hW : Measurable (fun B => wienerPast T (shiftedWiener ‖v‖ B)) :=
    (measurable_wienerPast T).comp (measurable_shiftedWiener ‖v‖)
  have hLaw := congrArg (fun m : Measure C(Iic T,ℝ) => m A)
    (shifted_radialWiener_compactPathLaw v hv T)
  change (P.map _ ) A = (_ : Measure C(Iic T, ℝ)) A at hLaw
  rw [Measure.map_apply hR hA, Measure.map_apply hW hA, withDensity_apply _ (hW hA),
    Measure.restrict_restrict (hW hA)] at hLaw
  have hPre : (fun B => wienerPast T (shiftedWiener ‖v‖ B)) ⁻¹' A =
      wienerAboveBarrier T (‖v‖-z) := by
    ext B
    change (∀ t : Iic T, z ≤ ‖v‖+B t.val) ↔ ∀ t : ℝ≥0, t ≤ T → 0 ≤ (‖v‖-z)+B t
    exact ⟨fun h t ht => by linarith only [h ⟨t,ht⟩],
      fun h t => by linarith only [h t.val t.property]⟩
  have hSub : wienerAboveBarrier T (‖v‖-z) ⊆ wienerAboveBarrier T ‖v‖ :=
    fun B hB t ht => by linarith only [hB t ht,hz]
  rw [hPre, Set.inter_eq_left.mpr hSub] at hLaw
  convert hLaw using 2
  ext B
  change (∀ t : ℝ≥0, t ≤ T → z ≤ shiftedRadialWiener v B t) ↔
    ∀ t : Iic T, z ≤ shiftedRadialWiener v B t.val
  exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t,ht⟩⟩

/-- Exact finite-horizon lower-barrier probability for the original
shifted three-coordinate Wiener radius. -/
theorem shifted_radialWiener_survival (v : R3) (hv : v ≠ 0) (T : ℝ≥0) (hT : 0 < T)
    (z : ℝ) (hz : 0 ≤ z) (hzv : z ≤ ‖v‖) :
    P {B | ∀ t : ℝ≥0, t ≤ T → z ≤ shiftedRadialWiener v B t} =
      ENNReal.ofReal ((‖v‖-z)/‖v‖) +
        ENNReal.ofReal (z/‖v‖) * W (wienerAboveBarrier T (‖v‖-z)) := by
  change P (radialAbove v T z) = _
  rw [radialAbove_apply v hv T z hz]
  have hMeas : Measurable (fun y : ℝ => ENNReal.ofReal ((z+y)/‖v‖)) := by fun_prop
  have hEnd := killedWienerEndpoint_lintegral T (‖v‖-z) _ hMeas
  simp only [show ∀ y : ℝ, z+((‖v‖-z)+y)=‖v‖+y by intro y; ring] at hEnd
  rw [← hEnd]
  exact killedEndpoint_weight T hT ‖v‖ z (norm_pos_iff.mpr hv) hz hzv


private theorem wienerAboveBarrier_scale (a : ℝ≥0) (ha : 0 < a) (x : ℝ) :
    W (wienerAboveBarrier (a^2) x) = W (wienerAboveBarrier 1 (x/(a:ℝ))) := by
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have haSq : 0 < a^2 := pow_pos ha _
  change standardWienerPathLaw.toMeasure _ = standardWienerPathLaw.toMeasure _
  nth_rw 2 [← standardWienerPathLaw_map_rescale a ha]
  rw [Measure.map_apply (measurable_wienerRescale a) (measurableSet_wienerAboveBarrier _ _)]
  congr 1
  ext B
  change (∀ t : ℝ≥0, t ≤ a^2 → 0 ≤ x+B t) ↔
    ∀ t : ℝ≥0, t ≤ 1 → 0 ≤ x/(a:ℝ) + (a:ℝ)⁻¹*B (a^2*t)
  have hEq (y : ℝ) : x/(a:ℝ) + (a:ℝ)⁻¹*y = (x+y)/(a:ℝ) := by ring_nf
  constructor
  · intro h t ht
    rw [hEq]
    exact div_nonneg (h (a^2*t) (mul_le_of_le_one_right zero_le ht)) haR.le
  · intro h t ht
    have hu : t/a^2 ≤ 1 := (div_le_one haSq).mpr ht
    have hBound := h (t/a^2) hu
    rw [hEq, mul_div_cancel₀ _ haSq.ne', le_div_iff₀ haR, zero_mul] at hBound
    exact hBound

private theorem wienerSurvivalLimit (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => W (wienerAboveBarrier (((n:ℝ≥0)+1)^2) a)) atTop (𝓝 0) := by
  let c := Real.sqrt (2 / Real.pi) * a
  have hBound (n : ℕ) : W (wienerAboveBarrier (((n:ℝ≥0)+1)^2) a) ≤
      ENNReal.ofReal (c/((n:ℝ)+1)) := by
    let q : ℝ≥0 := (n:ℝ≥0)+1
    have hq : 0 < q := by positivity
    have hqR : (q:ℝ) = (n:ℝ)+1 := by simp [q]
    have hReflect := (WP.Probability.BrownianReflection.minimum_reflection W
      (fun t (B : WienerPath) => B t) coordinate_isBrownian_standardWienerPathLaw
      (a/(q:ℝ)) (by positivity)).2
    have hForm : W.real (wienerAboveBarrier 1 (a/(q:ℝ))) ≤ c/((n:ℝ)+1) := by
      have hEq : wienerAboveBarrier 1 (a/(q:ℝ)) = {B : WienerPath |
          ∀ t : ℝ≥0, t ≤ 1 → -(a/(q:ℝ)) ≤ B t} := by
        ext B
        exact ⟨fun h t ht => by linarith only [h t ht],
          fun h t ht => by linarith only [h t ht]⟩
      rw [hEq, ← hqR, mul_div_assoc]
      exact hReflect
    rw [wienerAboveBarrier_scale q hq a, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hForm
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    exact (tendsto_atTop_add_const_right atTop (1:ℝ) h)
  have hR : Tendsto (fun n : ℕ => c/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop hN
  have hTop := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hR
  simp only [ENNReal.ofReal_zero, Function.comp_def] at hTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
    (fun _ => zero_le) hBound

/-- The probability that the original shifted radius never falls below
a prescribed nonnegative level is the normalized surviving height. -/
theorem shifted_radialWiener_survival_forever (v : R3) (hv : v ≠ 0)
    (z : ℝ) (hz : 0 ≤ z) (hzv : z ≤ ‖v‖) :
    P {B | ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t} = ENNReal.ofReal ((‖v‖-z)/‖v‖) := by
  let T (n : ℕ) : ℝ≥0 := ((n:ℝ≥0)+1)^2
  let E (n : ℕ) := radialAbove v (T n) z
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  have hMono : Monotone T := by
    intro n m hnm
    dsimp [T]
    gcongr
  have hE : Antitone E := fun _ _ hnm _ hB t ht => hB t (ht.trans (hMono hnm))
  have hMeas (n : ℕ) : MeasurableSet (E n) := by
    rw [show E n = (fun B => wienerPast (T n) (shiftedRadialWiener v B)) ⁻¹'
        compactAbove (T n) z by ext B; exact
      ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t,ht⟩⟩]
    exact (measurableSet_compactAbove _ _).preimage
      ((measurable_wienerPast _).comp (measurable_shiftedRadialWiener _))
  have hAll : (⋂ n, E n) = {B | ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t} := by
    ext B
    rw [mem_iInter]
    constructor
    · intro h t
      obtain ⟨n, hn⟩ := exists_nat_gt (t:ℝ)
      apply h n t
      change t ≤ ((n:ℝ≥0)+1)^2
      exact_mod_cast (show (t:ℝ) ≤ ((n:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    · exact fun h n t _ => h t
  have hLimit := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hMeas n).nullMeasurableSet) hE ⟨0, measure_ne_top _ _⟩
  rw [hAll] at hLimit
  let p := ENNReal.ofReal ((‖v‖-z)/‖v‖)
  let k := ENNReal.ofReal (z/‖v‖)
  have hW := wienerSurvivalLimit (‖v‖-z) (sub_nonneg.mpr hzv)
  have hS : Tendsto (fun n => p + k * W (wienerAboveBarrier (T n) (‖v‖-z))) atTop (𝓝 p) := by
    have hMul := ((ENNReal.continuous_const_mul (a := k) ENNReal.ofReal_ne_top).tendsto 0).comp hW
    simpa only [Function.comp_def, mul_zero, add_zero] using tendsto_const_nhds.add hMul
  have hSeq : P ∘ E = fun n => p+k*W (wienerAboveBarrier (T n) (‖v‖-z)) := by
    funext n
    exact shifted_radialWiener_survival v hv (T n) (hT n) z hz hzv
  rw [← hSeq] at hS
  exact tendsto_nhds_unique hLimit hS

/-- The measurable infimum of all heights of the original shifted radius. -/
def shiftedRadialWienerMinimum (v : R3) (B : RadialWienerCoordinates) : ℝ :=
  sInf (range (shiftedRadialWiener v B))

theorem shiftedRadialWienerMinimum_le_iff (v : R3) (B : RadialWienerCoordinates)
    (z : ℝ) : z ≤ shiftedRadialWienerMinimum v B ↔
      ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t := by
  have hBound : BddBelow (range (shiftedRadialWiener v B)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    change 0 ≤ ‖v + originalWienerVector t B‖
    exact norm_nonneg _
  exact ⟨fun h t => h.trans (csInf_le hBound ⟨t,rfl⟩),
    fun h => le_csInf (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t)⟩

theorem measurable_shiftedRadialWienerMinimum (v : R3) :
    Measurable (shiftedRadialWienerMinimum v) := by
  apply measurable_of_Iio
  intro z
  let A : Set WienerPath := ⋂ t : ℝ≥0, {f | z ≤ f t}
  have hA : MeasurableSet A :=
    (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hEq : shiftedRadialWienerMinimum v ⁻¹' Iio z = ((shiftedRadialWiener v) ⁻¹' A)ᶜ := by
    ext B
    simp only [mem_preimage, mem_Iio, mem_compl_iff, A, mem_iInter, mem_ofPred_eq,
      ← shiftedRadialWienerMinimum_le_iff, not_le]
  rw [hEq]
  exact (hA.preimage (measurable_shiftedRadialWiener v)).compl

/-- The all-time minimum of the actual shifted radius has the uniform
distribution on the interval from zero to its starting height. -/
theorem shifted_radialWiener_minimum_law (v : R3) (hv : v ≠ 0) :
    P.map (shiftedRadialWienerMinimum v) =
      (ENNReal.ofReal ‖v‖)⁻¹ • (volume.restrict (Icc 0 ‖v‖)) := by
  let x := ‖v‖
  have hx : 0 < x := norm_pos_iff.mpr hv
  have hMeas := measurable_shiftedRadialWienerMinimum v
  let _ : IsProbabilityMeasure (P.map (shiftedRadialWienerMinimum v)) :=
    (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  apply Measure.ext_of_Ici
  intro z
  rw [Measure.map_apply hMeas measurableSet_Ici, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ici]
  change P {B | z ≤ shiftedRadialWienerMinimum v B} =
    (ENNReal.ofReal x)⁻¹ * volume (Ici z ∩ Icc 0 x)
  have hSet : {B | z ≤ shiftedRadialWienerMinimum v B} =
      {B | ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t} := by
    ext B
    exact shiftedRadialWienerMinimum_le_iff v B z
  rw [hSet]
  rcases le_or_gt z 0 with hz | hz
  · have hRad : {B | ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t} = univ := by
      ext B
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro t
      change z ≤ ‖v + originalWienerVector t B‖
      exact hz.trans (norm_nonneg _)
    have hI : Ici z ∩ Icc 0 x = Icc 0 x :=
      Set.inter_eq_right.mpr fun _ hy => hz.trans hy.1
    rw [hRad, measure_univ, hI, Real.volume_Icc, sub_zero,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
  · rcases le_or_gt z x with hzx | hzx
    · have hI : Ici z ∩ Icc 0 x = Icc z x := by
        ext y
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hz.le.trans h.1,h.2⟩⟩
      rw [shifted_radialWiener_survival_forever v hv z hz.le hzx, hI, Real.volume_Icc,
        ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv, mul_comm]
    · have hRad : {B | ∀ t : ℝ≥0, z ≤ shiftedRadialWiener v B t} = ∅ := by
        ext B
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        have h0 := h 0
        change z ≤ ‖v+originalWienerVector 0 B‖ at h0
        have hVec : originalWienerVector 0 B = (0:R3) := by
          unfold originalWienerVector
          simp only [sub_self]
          change toLp 2 (0 : Fin 3 → ℝ) = 0
          exact toLp_zero 2
        rw [hVec, add_zero] at h0
        exact not_le.mpr hzx h0
      have hI : Ici z ∩ Icc 0 x = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hy,_,hyx⟩
        exact not_le.mpr hzx (hy.trans hyx)
      rw [hRad, hI, measure_empty, measure_empty, mul_zero]

end WP.Probability.Wiener
