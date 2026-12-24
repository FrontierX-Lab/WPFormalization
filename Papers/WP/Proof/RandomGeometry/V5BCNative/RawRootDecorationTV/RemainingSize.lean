import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.ActualLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.Conditional

/-! In (Y.10) the actual recorded large child has (n-O_{mathbb P}(1))
nonroot leaves. Tightness follows from complete-decoration TV convergence
and the finiteness of the side trees under the same native limiting law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.RawRootDecorationTV

open Common VertexRoot StarFactor NativeLawClosure SelectedChildJoint
open MeasureTheory Set Filter WP.V5.Brownian.Classical
open scoped ENNReal Topology

private def sideBudget (A : ℕ) : Set CompleteDecoration := {d | completeSideMass d ≤ A}

private theorem measurableSet_sideBudget (A : ℕ) : MeasurableSet (sideBudget A) :=
  measurableSet_le measurable_completeSideMass measurable_const

private theorem limiting_sideBudget_exhausts :
    Tendsto (fun A => infiniteCompleteDecorationLaw.real (sideBudget A)) atTop (𝓝 1) := by
  let := native_infiniteCompleteDecorationLaw_probability
  have hMono : Monotone sideBudget := fun _ _ hab _ ha => ha.trans hab
  have hUnion : (⋃ A, sideBudget A) = univ := by
    ext d
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨completeSideMass d,show completeSideMass d ≤ completeSideMass d by rfl⟩
  have he := tendsto_measure_iUnion_atTop (μ:=infiniteCompleteDecorationLaw) hMono
  rw [hUnion,measure_univ] at he
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp he
  change Tendsto (fun A => infiniteCompleteDecorationLaw.real (sideBudget A)) atTop
    (𝓝 ((1:ℝ≥0∞).toReal)) at h
  rwa [ENNReal.toReal_one] at h

private theorem completeEventTV_dominates
    (k : ℕ) (E : Set CompleteWithCemetery) (hE : MeasurableSet E) :
    |(finiteCompleteLaw (k+2)).real E -
        (infiniteCompleteDecorationLaw.map Sum.inr).real E| ≤ completeEventTV k := by
  let := native_finiteCompleteLaw_probability (k+2) (by omega)
  let := native_infiniteCompleteDecorationLaw_probability
  let : IsProbabilityMeasure (infiniteCompleteDecorationLaw.map
      (Sum.inr : CompleteDecoration → CompleteWithCemetery)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance
  rw [completeEventTV,measureTotalVariationDistance]
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨S,_,rfl⟩
    have hProb {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
        (U : Set α) : (0:ℝ) ≤ μ.real U ∧ μ.real U ≤ 1 := by
      refine ⟨ENNReal.toReal_nonneg,?_⟩
      rw [measureReal_def,← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ U)).trans_eq (measure_univ (μ:=μ)))
    have ⟨hF₀,hF₁⟩ := hProb (finiteCompleteLaw (k+2)) S
    have ⟨hI₀,hI₁⟩ := hProb (infiniteCompleteDecorationLaw.map
      (Sum.inr : CompleteDecoration → CompleteWithCemetery)) S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨E,hE,rfl⟩

/-- The finite conditioned forests have a unique recorded child bigger than
half the size with high probability, and the side mass removed from its
exact size is tight. Cemetery outcomes are excluded from the event. -/
theorem original_recorded_large_child_size_tight :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ k : ℕ in atTop,
      1 - ε ≤ (finiteConditionedForestLaw (k+2)).real
        {d | ∃ (C : CompleteDecoration) (t : FiniteTree),
          jointCode (k+2) d = Sum.inr (C,t) ∧ completeSideMass C ≤ A ∧
          t.1.numLeaves = k+2-completeSideMass C ∧ (k+2)/2 < t.1.numLeaves} := by
  intro ε hε
  obtain ⟨A,hA⟩ := ((tendsto_order.mp limiting_sideBudget_exhausts).1
    (1-ε/2) (by linarith)).exists
  let E : Set CompleteWithCemetery := Sum.inr '' sideBudget A
  have hE : MeasurableSet E := (measurableSet_sideBudget A).inr_image
  have heq : (infiniteCompleteDecorationLaw.map
      (Sum.inr : CompleteDecoration → CompleteWithCemetery)).real E =
      infiniteCompleteDecorationLaw.real (sideBudget A) := by
    rw [measureReal_def,Measure.map_apply measurable_inr hE,measureReal_def]
    rw [show Sum.inr ⁻¹' E = sideBudget A from preimage_image_eq _ Sum.inr_injective]
  refine ⟨A,?_⟩
  filter_upwards [(tendsto_order.mp actual_complete_decoration_tv_tendsto).2 (ε/2)
    (half_pos hε)] with k hk
  have hTV := completeEventTV_dominates k E hE
  rw [heq,abs_sub_comm] at hTV
  have hBound : 1-ε ≤ (finiteCompleteLaw (k+2)).real E := by
    linarith only [hk,hA,(le_abs_self _).trans hTV]
  have hRecorded : (finiteCompleteLaw (k+2)).real E =
      (finiteConditionedForestLaw (k+2)).real
        {d | ∃ (C : CompleteDecoration) (t : FiniteTree),
          jointCode (k+2) d = Sum.inr (C,t) ∧ completeSideMass C ≤ A ∧
          t.1.numLeaves = k+2-completeSideMass C ∧ (k+2)/2 < t.1.numLeaves} := by
    rw [measureReal_def,finiteCompleteLaw,Measure.map_apply (measurable_completeCode _) hE,
      measureReal_def]
    congr 1
    apply measure_congr
    have hSize : ∀ᵐ d ∂finiteConditionedForestLaw (k+2), forestLeafCount d = k+2 := by
      unfold finiteConditionedForestLaw
      exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_forestSize _)) _
    filter_upwards [hSize] with d hd
    apply propext
    change completeCode (k+2) d ∈ E ↔ _
    have hForget := jointCode_forget (k+2) d
    cases hCode : jointCode (k+2) d with
    | inl u =>
      rw [hCode] at hForget
      change Sum.inl u = completeCode (k+2) d at hForget
      rw [← hForget]
      constructor
      · rintro ⟨C,_,h⟩
        cases h
      · rintro ⟨C,t,h,_,_,_⟩
        cases h
    | inr D =>
      obtain ⟨C,t⟩ := D
      rw [hCode] at hForget
      change Sum.inr C = completeCode (k+2) d at hForget
      rw [← hForget]
      have hChild := actual_recorded_child_size (k+2) d hd C t hCode
      have hLarge : (k+2)/2 < t.1.numLeaves := hChild.1 ▸ hChild.2
      constructor
      · rintro ⟨D,hD,h⟩
        have he : D = C := Sum.inr.inj h
        exact ⟨C,t,rfl,he ▸ hD,hChild.1,hLarge⟩
      · rintro ⟨D,u,h,hs,_,_⟩
        have he := congrArg Prod.fst (Sum.inr.inj h)
        exact ⟨D,hs,congrArg Sum.inr he.symm⟩
  rwa [← hRecorded]

end WP.V5.Brownian.BC.RawRootDecorationTV
