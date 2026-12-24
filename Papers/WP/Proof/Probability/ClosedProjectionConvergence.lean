import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak convergence through closed projections of a relation on asymptotically
concentrating truncations. Neither the whole relation nor its bad event is
assumed measurable or closed. No compactness/Polish hypothesis is imposed on
the state spaces; only the stated closed projections are needed. -/
noncomputable section
universe u v w
namespace WP.Probability
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-- An outer-measure bound for a possibly nonmeasurable failed relation. -/
theorem measure_preimage_le_bad_relation_add_projection
    {E : Type u} {S : Type v} {Ω : Type w} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → E) (Y : Ω → S) (R : E → S → Prop)
    (K C : Set S) (A : Set E)
    (hsource : ∀ x y, R x y → y ∈ K → y ∈ C → x ∈ A) :
    μ (Y ⁻¹' C) ≤ μ {ω | ¬R (X ω) (Y ω)} +
      (μ (X ⁻¹' A) + μ {ω | Y ω ∉ K}) := by
  classical
  have hs : Y ⁻¹' C ⊆ {ω | ¬R (X ω) (Y ω)} ∪
      ((X ⁻¹' A) ∪ {ω | Y ω ∉ K}) := by
    intro ω hω
    by_cases hR : R (X ω) (Y ω)
    · by_cases hK : Y ω ∈ K
      · exact Or.inr (Or.inl (hsource _ _ hR hK hω))
      · exact Or.inr (Or.inr hK)
    · exact Or.inl hR
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))

/-- Closed-projection Portmanteau criterion on varying probability spaces.
The sets `K j` and projections `A j C` are fixed truncation families. Their
closure/concentration properties are hypotheses, not a replacement topology.
`htarget` can follow from almost sure uniqueness of the limiting relation. -/
theorem lawConverges_of_closed_projections
    {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {S : Type v} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (Y : (n : ℕ) → Ω n → S)
    (Q : ProbabilityMeasure E) (F : E → S)
    (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hF : AEMeasurable F Q)
    (R : E → S → Prop) (K : ℕ → Set S) (A : ℕ → Set S → Set E)
    (hclosed : ∀ j C, IsClosed C → IsClosed (A j C))
    (hsource : ∀ j C x y, R x y → y ∈ K j → y ∈ C → x ∈ A j C)
    (htarget : ∀ j C, ∀ᵐ x ∂(Q : Measure E), x ∈ A j C → F x ∈ C)
    (hbad : Tendsto (fun n => (μ n) {ω | ¬R (X n ω) (Y n ω)}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ n in atTop,
      (μ n) {ω | Y n ω ∉ K j} ≤ ENNReal.ofReal ε)
    (hLaw : LawConverges μ X Q id) : LawConverges μ Y Q F := by
  have hx := (lawConverges_iff_tendstoInDistribution μ X Q id hX aemeasurable_id).mp hLaw
  apply (lawConverges_iff_tendstoInDistribution μ Y Q F hY hF).mpr
  refine ⟨hY, hF, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  change limsup (fun n => (μ n).map (Y n) C) atTop ≤ (Q : Measure E).map F C
  simp only [Measure.map_apply_of_aemeasurable (hY _) hC.measurableSet,
    Measure.map_apply_of_aemeasurable hF hC.measurableSet]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨j, hj⟩ := htight (ε : ℝ) (by exact_mod_cast hε)
  have hbound : ∀ᶠ n in atTop,
      (μ n) (Y n ⁻¹' C) ≤ (μ n) {ω | ¬R (X n ω) (Y n ω)} +
        ((μ n) (X n ⁻¹' A j C) + (ε : ℝ≥0∞)) := by
    filter_upwards [hj] with n hn
    have hn' : (μ n) {ω | Y n ω ∉ K j} ≤ (ε : ℝ≥0∞) := by simpa using hn
    exact (measure_preimage_le_bad_relation_add_projection (μ n) (X n) (Y n)
      R (K j) C (A j C) (hsource j C)).trans
        (add_le_add le_rfl (add_le_add le_rfl hn'))
  calc
    limsup (fun n => (μ n) (Y n ⁻¹' C)) atTop
        ≤ limsup (fun n => (μ n) {ω | ¬R (X n ω) (Y n ω)} +
          ((μ n) (X n ⁻¹' A j C) + (ε : ℝ≥0∞))) atTop := limsup_le_limsup hbound
    _ = limsup (fun n => (μ n) (X n ⁻¹' A j C) + (ε : ℝ≥0∞)) atTop :=
      ENNReal.limsup_add_of_left_tendsto_zero hbad _
    _ = limsup (fun n => (μ n) (X n ⁻¹' A j C)) atTop + (ε : ℝ≥0∞) :=
      limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (Q : Measure E) (A j C) + (ε : ℝ≥0∞) := by
      apply add_le_add _ le_rfl
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        hx.tendsto (hclosed j C hC)
      change limsup (fun n => (μ n).map (X n) (A j C)) atTop ≤
        (Q : Measure E).map id (A j C) at hp
      simpa only [Measure.map_apply_of_aemeasurable (hX _) (hclosed j C hC).measurableSet,
        Measure.map_id] using hp
    _ ≤ (Q : Measure E) (F ⁻¹' C) + (ε : ℝ≥0∞) :=
      add_le_add (measure_mono_ae (htarget j C)) le_rfl

end WP.Probability
