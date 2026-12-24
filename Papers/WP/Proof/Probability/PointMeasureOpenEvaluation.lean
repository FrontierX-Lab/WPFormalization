import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped _root_.Topology ENNReal CompactlySupported

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [LocallyCompactSpace E]

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] in
theorem pointMeasure_compactTest_continuous (f : C_c(E, ℝ)) :
    Continuous (fun ξ : PointMeasure E => ∫ x, f x ∂ξ.toMeasure) := by
  have h : Continuous (fun ξ : PointMeasure E =>
      fun g : C_c(E, ℝ) => ∫ x, g x ∂ξ.toMeasure) := continuous_induced_dom
  exact (continuous_apply f).comp h

theorem pointMeasure_open_eq_iSup_integral {U : Set E} (hU : IsOpen U)
    (ξ : PointMeasure E) :
    ξ.toMeasure U = ⨆ (f : E → ℝ) (_ : Continuous f) (_ : HasCompactSupport f)
      (_ : EqOn f 0 Uᶜ) (_ : 0 ≤ f) (_ : f ≤ 1),
        ENNReal.ofReal (∫ x, f x ∂ξ.toMeasure) := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro r hr
    obtain ⟨K, hKU, hK, hrK⟩ : ∃ K ⊆ U, IsCompact K ∧ r < ξ.toMeasure K := by
      simpa only [hU.measure_eq_iSup_isCompact ξ.toMeasure, lt_iSup_iff, exists_prop] using hr
    obtain ⟨f, hfK, hfU, hfc, hfr⟩ := exists_continuous_one_zero_of_isCompact
      hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
    simp only [lt_iSup_iff, exists_prop]
    refine ⟨f, f.continuous, hfc, hfU, (fun x => (hfr x).1), (fun x => (hfr x).2), ?_⟩
    apply hrK.trans_le
    exact (f.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
      (Filter.Eventually.of_forall fun x => (hfr x).1) (fun x hx => by simp [hfK hx])
  · apply iSup_le
    intro f
    apply iSup_le
    intro _
    apply iSup_le
    intro _
    apply iSup_le
    intro hfU
    apply iSup_le
    intro _
    apply iSup_le
    intro hf1
    exact integral_le_measure (fun x _ => hf1 x) (fun x hx => (hfU hx).le)

theorem pointMeasure_open_eval_lowerSemicontinuous {U : Set E} (hU : IsOpen U) :
    LowerSemicontinuous (fun ξ : PointMeasure E => ξ.toMeasure U) := by
  simp_rw [pointMeasure_open_eq_iSup_integral hU]
  apply lowerSemicontinuous_iSup
  intro f
  apply lowerSemicontinuous_iSup
  intro hf
  apply lowerSemicontinuous_iSup
  intro hfc
  apply lowerSemicontinuous_iSup
  intro _
  apply lowerSemicontinuous_iSup
  intro _
  apply lowerSemicontinuous_iSup
  intro _
  exact (ENNReal.continuous_ofReal.comp
    (pointMeasure_compactTest_continuous ⟨⟨f, hf⟩, hfc⟩)).lowerSemicontinuous

end WP.Probability
