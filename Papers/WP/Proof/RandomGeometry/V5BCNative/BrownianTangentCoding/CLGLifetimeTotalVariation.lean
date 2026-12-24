import Papers.WP.Proof.Probability.V5BrownianClassicalStatements
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeDensity

/-! Apply the uniform density bound to the actual probability laws of
the CLG lifetime readouts. Taking complements gives the reverse
difference, so a single upper bound suffices on all events. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

private theorem totalVariationDistance_le_of_probability_domination
    {E : Type*} [MeasurableSpace E] (μ ν : ProbabilityMeasure E)
    {K : ℝ} (hK : 1 ≤ K) (h : μ.toMeasure ≤ ENNReal.ofReal K • ν.toMeasure) :
    totalVariationDistance μ ν ≤ K-1 := by
  unfold totalVariationDistance
  have hn : Set.Nonempty {r : ℝ | ∃ S : Set E, MeasurableSet S ∧
      r = |μ.toMeasure.real S - ν.toMeasure.real S|} :=
    ⟨0, ∅, MeasurableSet.empty, by simp⟩
  apply csSup_le hn
  rintro _ ⟨A,hA,rfl⟩
  have hUpper (S : Set E) (hS : MeasurableSet S) :
      μ.toMeasure.real S - ν.toMeasure.real S ≤ K-1 := by
    have hm := Measure.le_iff.mp h S hS
    rw [Measure.smul_apply,smul_eq_mul] at hm
    have hFin : ENNReal.ofReal K * ν.toMeasure S ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hreal := ENNReal.toReal_mono hFin hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ K)] at hreal
    have hs : ν.toMeasure.real S ≤ 1 := measureReal_le_one
    calc
      μ.toMeasure.real S - ν.toMeasure.real S ≤ K * ν.toMeasure.real S - ν.toMeasure.real S :=
        sub_le_sub_right hreal _
      _ = (K-1)*ν.toMeasure.real S := by ring
      _ ≤ K-1 := mul_le_of_le_one_right (sub_nonneg.mpr hK) hs
  have hc := hUpper Aᶜ hA.compl
  rw [measureReal_compl hA,measureReal_compl hA,probReal_univ,probReal_univ] at hc
  exact abs_le.mpr ⟨by linarith only [hc],hUpper A hA⟩

/-- The explicit lifetime-triplet density gives a total-variation estimate
at every duration greater than the sum of the two end-window lengths. -/
theorem clgLifetimeTriplet_totalVariation_le
    {E : Type*} [MeasurableSpace E] (finite plane : ProbabilityMeasure E)
    (T c : ℝ) (hc : 0 ≤ c) (hT : c < T)
    (height₁ height₂ tailMin : E → ℝ)
    (hDensity : finite.toMeasure = plane.toMeasure.withDensity
      (fun x => ENNReal.ofReal (clgPrintedLifetimeDensity T (T-c) (height₁ x) (height₂ x) (tailMin x)))) :
    totalVariationDistance finite plane ≤ (T/(T-c))*Real.sqrt (T/(T-c))-1 := by
  have hGap := sub_pos.mpr hT
  have hPos : 0 < T := hc.trans_lt hT
  have hRatio : 1 ≤ T/(T-c) := (le_div_iff₀ hGap).mpr (by linarith)
  have hK : 1 ≤ (T/(T-c))*Real.sqrt (T/(T-c)) := by
    have hSqrt : 1 ≤ Real.sqrt (T/(T-c)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hRatio
    simpa only [one_mul] using mul_le_mul hRatio hSqrt zero_le_one (le_trans zero_le_one hRatio)
  apply totalVariationDistance_le_of_probability_domination finite plane hK
  rw [hDensity,← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal <| by
    rw [clgPrintedLifetimeDensity_eq T (T-c) _ _ _ hPos hGap]
    exact (clgLifetimeDensity_nonneg_le T (T-c) _ _ _ hPos hGap).2

end WP.V5.Brownian.TangentCoding
