import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafConcentration

/-! A Gaussian leaf-tail bound retaining the original joint lattice point factor. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private def wordLeafResidual {n : ℕ} (x : Fin n → ℕ × ℕ) : ℝ :=
  ((actualMarkedWordSum x).2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean

private theorem wordLeafResidual_eq {n : ℕ} (x : Fin n → ℕ × ℕ) :
    wordLeafResidual x = (∑ i, ((x i).2 : ℝ)) - (n : ℝ) * actualBCMarkedRedMean := by
  unfold wordLeafResidual actualMarkedWordSum
  simp only [Prod.snd_sum, actualBCMarkedOffspringStep, Int.cast_sum, Int.cast_natCast]

private theorem wordLeafResidual_partition (m k : ℕ) (x : Fin (m + k) → ℕ × ℕ) :
    wordLeafResidual x = wordLeafResidual (actualMarkedWordPartition m k x).1 +
      wordLeafResidual (actualMarkedWordPartition m k x).2 := by
  unfold wordLeafResidual
  rw [actualMarkedWordSum_partition, Prod.snd_add]
  push_cast
  ring

/-- An original terminal-block point bound controls the endpoint weighting of any block event. -/
theorem actualMarkedBridge_lintegral_terminal_bound (m k : ℕ)
    (B : Set (Fin m → ℕ × ℕ)) (z : (Fin m → ℕ × ℕ) → ℤ × ℤ)
    (C : ℝ) (hC : 0 ≤ C) (hk : 0 < k)
    (hBound : ∀ w, (k : ℝ) * actualMarkedBridgePointMass k w ≤ C) :
    (∫⁻ a in B, actualMarkedWordProbability k {b | actualMarkedWordSum b = z a}
        ∂actualMarkedWordProbability m).toReal ≤
      (C / (k : ℝ)) * (actualMarkedWordProbability m).real B := by
  let μ := actualMarkedWordProbability m
  let ν := actualMarkedWordProbability k
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 ≤ C / (k : ℝ) := div_nonneg hC hk'.le
  have hMono (a : Fin m → ℕ × ℕ) :
      ν {b | actualMarkedWordSum b = z a} ≤ ENNReal.ofReal (C / (k : ℝ)) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).2
    apply (le_div_iff₀ hk').2
    rw [mul_comm]
    exact hBound (z a)
  have hL : (∫⁻ a in B, ν {b | actualMarkedWordSum b = z a} ∂μ) ≤
      ENNReal.ofReal (C / (k : ℝ)) * μ B := by
    simpa only [lintegral_const, Measure.restrict_apply_univ] using
      (lintegral_mono (μ := μ.restrict B) hMono)
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)) hL
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd, measureReal_def] using hReal

/-- Splitting into two original independent blocks allows the joint bridge
point bound to be retained while using a leaf deviation in the other block. -/
theorem actualMarkedBridge_pointMass_offcenter_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m k : ℕ, 0 < m → 0 < k → ∀ z : ℤ × ℤ,
      let d := |(z.2 : ℝ) - ((m + k : ℕ) : ℝ) * actualBCMarkedRedMean| / 2
      actualMarkedBridgePointMass (m + k) z ≤
        (C / (k : ℝ)) * (2 * Real.exp (-2 * d^2 / (m : ℝ))) +
          (C / (m : ℝ)) * (2 * Real.exp (-2 * d^2 / (k : ℝ))) := by
  obtain ⟨C, hC, hPoint⟩ := actualMarkedBridge_pointMass_uniform_bound
  refine ⟨C, hC, fun m k hm hk z => ?_⟩
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let ν := actualMarkedWordProbability (m + k)
  let d := |(z.2 : ℝ) - ((m + k : ℕ) : ℝ) * actualBCMarkedRedMean| / 2
  let A : Set (Fin m → ℕ × ℕ) := {a | d ≤ |wordLeafResidual a|}
  let B : Set (Fin k → ℕ × ℕ) := {b | d ≤ |wordLeafResidual b|}
  let E : Set (Fin (m + k) → ℕ × ℕ) := {x | actualMarkedWordSum x = z}
  let E₁ : Set (Fin (m + k) → ℕ × ℕ) :=
    {x | (actualMarkedWordPartition m k x).1 ∈ A ∧ actualMarkedWordSum x = z}
  let E₂ : Set (Fin (m + k) → ℕ × ℕ) :=
    {x | (actualMarkedWordPartition m k x).2 ∈ B ∧ actualMarkedWordSum x = z}
  have hSub : E ⊆ E₁ ∪ E₂ := by
    intro x hx
    have hZ : actualMarkedWordSum x = z := hx
    by_contra! h
    have h₁ : |wordLeafResidual (actualMarkedWordPartition m k x).1| < d := by
      apply lt_of_not_ge
      intro hA
      exact h (Or.inl ⟨hA, hZ⟩)
    have h₂ : |wordLeafResidual (actualMarkedWordPartition m k x).2| < d := by
      apply lt_of_not_ge
      intro hB
      exact h (Or.inr ⟨hB, hZ⟩)
    have hSum := (wordLeafResidual_partition m k x)
    have hAbs := abs_add_le (wordLeafResidual (actualMarkedWordPartition m k x).1)
      (wordLeafResidual (actualMarkedWordPartition m k x).2)
    rw [← hSum] at hAbs
    unfold wordLeafResidual at hAbs
    rw [hZ] at hAbs
    dsimp [d, wordLeafResidual] at h₁ h₂
    linarith
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) (by norm_num)
  have hA : (actualMarkedWordProbability m).real A ≤ 2 * Real.exp (-2 * d^2 / (m : ℝ)) := by
    unfold A
    simp_rw [wordLeafResidual_eq]
    exact actualMarkedWord_leafResidual_abs_tail m d hd
  have hB : (actualMarkedWordProbability k).real B ≤ 2 * Real.exp (-2 * d^2 / (k : ℝ)) := by
    unfold B
    simp_rw [wordLeafResidual_eq]
    exact actualMarkedWord_leafResidual_abs_tail k d hd
  have hFirst : ν.real E₁ ≤ (C / (k : ℝ)) * (actualMarkedWordProbability m).real A := by
    rw [measureReal_def]
    unfold ν E₁
    rw [actualMarkedBridge_firstBlock]
    exact actualMarkedBridge_lintegral_terminal_bound m k A _ C hC hk (hPoint k hk)
  have hLast : ν.real E₂ ≤ (C / (m : ℝ)) * (actualMarkedWordProbability k).real B := by
    rw [measureReal_def]
    unfold ν E₂
    rw [actualMarkedBridge_lastBlock]
    exact actualMarkedBridge_lintegral_terminal_bound k m B _ C hC hm (hPoint m hm)
  change ν.real E ≤ (C / (k : ℝ)) * (2 * Real.exp (-2 * d^2 / (m : ℝ))) +
    (C / (m : ℝ)) * (2 * Real.exp (-2 * d^2 / (k : ℝ)))
  exact (measureReal_mono hSub).trans <| (measureReal_union_le E₁ E₂).trans <|
    add_le_add (hFirst.trans (mul_le_mul_of_nonneg_left hA (by positivity)))
      (hLast.trans (mul_le_mul_of_nonneg_left hB (by positivity)))

end WP.V5.Brownian.BC.OrdinaryOffspring
