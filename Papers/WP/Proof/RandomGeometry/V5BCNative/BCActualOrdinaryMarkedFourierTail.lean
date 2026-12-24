import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLattice

/-! Uniform control of the actual two-dimensional marked character away
from its single lattice period in the integration square. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The original marked offspring characteristic function is continuous
in both frequencies. -/
theorem actualBCMarkedOffspring_characteristic_continuous :
    Continuous actualBCMarkedOffspringCharacteristic := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  unfold actualBCMarkedOffspringCharacteristic integerPairBridgeCharacteristic
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro t
    exact (measurable_of_countable _).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall fun m => (norm_integerPairBridgePhase _ _).le
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro m
    unfold integerPairBridgePhase integerBridgePhase
    fun_prop

/-- Away from the origin in the fundamental square, a single strict
characteristic modulus bound holds for the actual marked law. -/
theorem actualBCMarkedOffspring_characteristic_uniform_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t : ℝ × ℝ,
      |t.1| ≤ Real.pi → |t.2| ≤ Real.pi → ε ≤ ‖t‖ →
        ‖actualBCMarkedOffspringCharacteristic t‖ ≤ q := by
  let K : Set (ℝ × ℝ) :=
    (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) ∩ {t | ε ≤ ‖t‖}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)
  by_cases hEmpty : K.Nonempty
  · obtain ⟨t, ht, hMax⟩ := hK.exists_isMaxOn hEmpty
      actualBCMarkedOffspring_characteristic_continuous.norm.continuousOn
    have ht₁ : |t.1| ≤ Real.pi := abs_le.mpr ht.1.1
    have ht₂ : |t.2| ≤ Real.pi := abs_le.mpr ht.1.2
    have hNZ : t.1 ≠ 0 ∨ t.2 ≠ 0 := by
      by_contra! h
      have ht0 : t = (0 : ℝ × ℝ) := Prod.ext h.1 h.2
      have hb : ε ≤ ‖t‖ := ht.2
      rw [ht0, norm_zero] at hb
      exact (not_le_of_gt hε) hb
    refine ⟨‖actualBCMarkedOffspringCharacteristic t‖, norm_nonneg _,
      actualBCMarkedOffspring_characteristic_norm_lt_one ht₁ ht₂ hNZ, ?_⟩
    exact fun x hx₁ hx₂ hx₃ => hMax ⟨⟨abs_le.mp hx₁, abs_le.mp hx₂⟩, hx₃⟩
  · refine ⟨0, le_rfl, zero_lt_one, fun t ht₁ ht₂ ht₃ => ?_⟩
    exact (hEmpty ⟨t, ⟨⟨abs_le.mp ht₁, abs_le.mp ht₂⟩, ht₃⟩⟩).elim

end WP.V5.Brownian.BC.OrdinaryOffspring
