import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.ChildTail
import Mathlib.Analysis.PSeries

/-! Concentration of the original traversal length given the exact physical leaf count. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

/-- The ratio of actual physical leaves to the original marked word length. -/
def originalOrdinaryMarkedLeafProportion (t : FiniteTree) : ℝ :=
  (t.1.numLeaves : ℝ) / ((ordinaryMarkedWordReadout t).length : ℝ)

/-- For a fixed physical leaf count, an order-one deviation of the
original leaf proportion has exponentially small unconditioned angular mass. -/
theorem originalOrdinaryMarked_leafProportion_largeDeviation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ leaves : ℕ, 2 ≤ leaves → ∀ ε : ℝ, 0 < ε →
      criticalTreeMeasure (Real.pi / 2)
        {t | t.1.numLeaves = leaves ∧
          ε ≤ |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean|} ≤
        ENNReal.ofReal (C * Real.exp (-(ε^2 / 2) * (leaves : ℝ))) := by
  obtain ⟨C, hC, hEnv⟩ := originalOrdinaryMarked_length_leaves_gaussian_envelope
  let u (n : ℕ) : ℝ := ((n : ℝ)^2)⁻¹
  have hU : Summable u := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hUnn (n : ℕ) : 0 ≤ u n := by unfold u; positivity
  refine ⟨C * ∑' n, u n, mul_nonneg hC (tsum_nonneg hUnn), fun leaves hLeaves ε hε => ?_⟩
  let μ := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let c := ε^2 / 2
  let R (n : ℕ) : Set FiniteTree :=
    {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves}
  let A (n : ℕ) : Set FiniteTree :=
    if ε ≤ |(leaves : ℝ) / (n : ℝ) - actualBCMarkedRedMean| then R n else ∅
  let E : Set FiniteTree := {t | t.1.numLeaves = leaves ∧
    ε ≤ |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean|}
  have hSub : E ⊆ ⋃ n, A n := by
    intro t ht
    have hLeaf : t.1.numLeaves = leaves := ht.1
    have hAbs := ht.2
    unfold originalOrdinaryMarkedLeafProportion at hAbs
    rw [hLeaf] at hAbs
    exact mem_iUnion.mpr ⟨(ordinaryMarkedWordReadout t).length, by
      unfold A
      rw [ite_eq_left hAbs]
      exact ⟨rfl, hLeaf⟩⟩
  have hPoint (n : ℕ) :
      μ (A n) ≤ ENNReal.ofReal (C * Real.exp (-c * (leaves : ℝ)) * u n) := by
    by_cases hA : ε ≤ |(leaves : ℝ) / (n : ℝ) - actualBCMarkedRedMean|
    · unfold A
      rw [ite_eq_left hA]
      by_cases hn : leaves ≤ n
      · have hn₂ : 2 ≤ n := hLeaves.trans hn
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        let r := ordinaryMarkedLeafResidual n leaves
        have hE : |(leaves : ℝ) / (n : ℝ) - actualBCMarkedRedMean| = |r| / (n : ℝ) := by
          have hRatio : (leaves : ℝ) / (n : ℝ) - actualBCMarkedRedMean = r / (n : ℝ) := by
            dsimp [r, ordinaryMarkedLeafResidual]
            field_simp
          rw [hRatio, abs_div, abs_of_pos hn']
        rw [hE] at hA
        have hAN := (le_div_iff₀ hn').1 hA
        have hSq := (sq_le_sq₀ (by positivity : 0 ≤ ε * (n : ℝ)) (abs_nonneg r)).2 hAN
        rw [sq_abs, mul_pow] at hSq
        have hL : (leaves : ℝ) ≤ n := by exact_mod_cast hn
        have hExp : Real.exp (-r^2 / (2 * (n : ℝ))) ≤ Real.exp (-c * (leaves : ℝ)) := by
          apply Real.exp_le_exp.mpr
          apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * (n : ℝ))).2
          dsimp [c]
          have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ ε^2 * (n : ℝ) by positivity)
          nlinarith
        have hReal : (n : ℝ)^2 * (μ (R n)).toReal ≤ C * Real.exp (-c * (leaves : ℝ)) :=
          (hEnv n hn₂ leaves).trans (mul_le_mul_of_nonneg_left hExp hC)
        apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2
        unfold u
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (sq_pos_of_pos hn')).2 (by simpa only [mul_comm] using hReal)
      · rw [show μ (R n) = 0 from originalOrdinaryMarked_length_leaves_zero_of_lt (lt_of_not_ge hn)]
        exact zero_le
    · unfold A
      rw [ite_eq_right hA, measure_empty]
      exact zero_le
  change μ E ≤ _
  calc
    μ E ≤ ∑' n : ℕ, μ (A n) := (measure_mono hSub).trans (measure_iUnion_le _)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-c * (leaves : ℝ)) * u n) :=
      ENNReal.tsum_le_tsum hPoint
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (hU.mul_left (C * Real.exp (-c * (leaves : ℝ)))),
        hU.tsum_mul_left]
      congr 1
      ring

/-- Conditioning the original half-type angular tree on its true leaf
count forces its original traversal length to have the expected leaf ratio. -/
theorem originalOrdinaryMarked_leafProportion_conditioned (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real
      {t | ε ≤ |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hLarge⟩ := originalOrdinaryMarked_leafProportion_largeDeviation
  let c := ε^2 / 2
  let b := NativeTVApplication.childTailConstant / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := half_pos NativeTVApplication.childTailConstant_pos
  have hDen := NativeTVApplication.ordinaryLeafMass_regularVariation.eventually
    (lt_mem_nhds (show b < NativeTVApplication.childTailConstant by
      dsimp [b]; linarith [NativeTVApplication.childTailConstant_pos]))
  let B : Set FiniteTree := {t | ε ≤
    |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean|}
  have hMeas : MeasurableSet B := by
    have h : Measurable originalOrdinaryMarkedLeafProportion :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_nonrootLeaves |>.div
        ((measurable_of_countable (fun w : List (ℕ × ℕ) => (w.length : ℝ))).comp
          measurable_ordinaryMarkedWordReadout)
    exact measurableSet_le measurable_const (h.sub_const _).abs
  change Tendsto (fun leaves : ℕ => (ChildLaw.conditionedChild leaves).real B) atTop (𝓝 0)
  have hAbove : Tendsto (fun leaves : ℕ => (C / b) *
      ((leaves : ℝ)^((3 : ℝ) / 2) * Real.exp (-c * (leaves : ℝ)))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℝ) / 2) c hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C / b)
    simpa only [Function.comp_apply, mul_zero] using h
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hAbove
  filter_upwards [eventually_ge_atTop 2, hDen] with leaves hLeaves hDen
  have hLeaves' : 0 < (leaves : ℝ) := by exact_mod_cast (by omega : 0 < leaves)
  have hP : 0 < (leaves : ℝ)^(-((3 : ℝ) / 2)) :=
    Real.rpow_pos_of_pos hLeaves' _
  have hD : b * (leaves : ℝ)^(-((3 : ℝ) / 2)) ≤ (ordinaryLeafMass leaves).toReal :=
    (le_div_iff₀ hP).1 hDen.le
  have hPos : 0 < (ordinaryLeafMass leaves).toReal := (mul_pos hb hP).trans_le hD
  have hMeasure := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLarge leaves hLeaves ε hε)
  rw [ENNReal.toReal_ofReal (by positivity)] at hMeasure
  have hB : B ∩ {t : FiniteTree | t.1.numLeaves = leaves} =
      {t | t.1.numLeaves = leaves ∧
        ε ≤ |originalOrdinaryMarkedLeafProportion t - actualBCMarkedRedMean|} :=
    inter_comm _ _
  rw [measureReal_def, ChildLaw.conditionedChild, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hMeas, hB, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [← div_eq_inv_mul]
  calc
    _ ≤ (C * Real.exp (-c * (leaves : ℝ))) / (ordinaryLeafMass leaves).toReal :=
      div_le_div_of_nonneg_right hMeasure hPos.le
    _ ≤ (C * Real.exp (-c * (leaves : ℝ))) / (b * (leaves : ℝ)^(-((3 : ℝ) / 2))) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hb hP) hD
    _ = _ := by
      rw [Real.rpow_neg hLeaves'.le]
      field_simp [hb.ne', (Real.rpow_pos_of_pos hLeaves' ((3 : ℝ) / 2)).ne']

end WP.V5.Brownian.BC.OrdinaryOffspring
