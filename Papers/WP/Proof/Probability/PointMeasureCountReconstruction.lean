import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Exploratory count reconstruction. Formal source remains frozen.

The reusable reconstruction lemmas isolate second countability. The separate
`PointMeasureCountInterfaces` module instantiates it using the actual
compact-test vague topology and discharges the exact registered roots.
-/

noncomputable section

namespace WP.Probability.CountReconstruction

open MeasureTheory Filter Set TopologicalSpace
open scoped _root_.Topology CompactlySupported ENNReal NNReal

theorem measurable_of_induced_pi {A B I : Type*} [MeasurableSpace A]
    [tB : TopologicalSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (q : B → I → ℝ) (ht : tB = TopologicalSpace.induced q inferInstance)
    (f : A → B) (hf : ∀ i, Measurable (fun a => q (f a) i)) : Measurable f := by
  let S : Set (Set (I → ℝ)) :=
    {g | ∃ (s : I → Set ℝ) (i : Finset I), (∀ a ∈ i, IsOpen (s a)) ∧ g = pi (↑i) s}
  have htop : tB = TopologicalSpace.generateFrom (preimage q '' S) := by
    rw [ht, pi_eq_generateFrom, induced_generateFrom_eq]
  have hb : ‹MeasurableSpace B› = MeasurableSpace.generateFrom (preimage q '' S) := by
    rw [BorelSpace.measurable_eq (α := B), borel_eq_generateFrom_of_subbasis htop]
  rw [hb]
  apply measurable_generateFrom
  rintro _ ⟨_, ⟨s, i, hi, rfl⟩, rfl⟩
  have he : f ⁻¹' (q ⁻¹' pi (↑i) s) = ⋂ j ∈ i, (fun a => q (f a) j) ⁻¹' s j := by
    ext a
    simp
  rw [he]
  exact MeasurableSet.biInter i.finite_toSet.countable (fun j hj => hf j (hi j hj).measurableSet)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

theorem pointMeasure_measurable_of_integrals [SecondCountableTopology (PointMeasure E)]
    {Ω : Type*} [MeasurableSpace Ω] (Ξ : Ω → PointMeasure E)
    (h : ∀ f : C_c(E, ℝ), Measurable (fun ω => ∫ x, f x ∂(Ξ ω).toMeasure)) :
    Measurable Ξ :=
  measurable_of_induced_pi
    (fun ξ : PointMeasure E => fun f : C_c(E, ℝ) => ∫ x, f x ∂ξ.toMeasure) rfl Ξ h

theorem pointMeasure_aemeasurable_of_integrals [SecondCountableTopology (PointMeasure E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure E)
    (h : ∀ f : C_c(E, ℝ), AEMeasurable (fun ω => ∫ x, f x ∂(Ξ ω).toMeasure) μ) :
    AEMeasurable Ξ μ := by
  apply NullMeasurable.aemeasurable
  exact @pointMeasure_measurable_of_integrals E _ _ _ (NullMeasurableSpace Ω μ) _ Ξ
    (fun f => (h f).nullMeasurable.measurable')

theorem pointMeasure_aemeasurable_of_nullMeasurable_toMeasure
    [BorelSpace E] [SecondCountableTopology (PointMeasure E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure E)
    (h : NullMeasurable (fun ω => (Ξ ω).toMeasure) μ) : AEMeasurable Ξ μ := by
  apply pointMeasure_aemeasurable_of_integrals μ Ξ
  intro f
  apply NullMeasurable.aemeasurable
  let κ : ProbabilityTheory.Kernel (NullMeasurableSpace Ω μ) E :=
    ⟨fun ω => (Ξ ω).toMeasure, h.measurable'⟩
  exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- Prefix counts reconstruct the ordinary measurable family of underlying
measures; this statement does not require any topology on the point-measure
space beyond the one already in its definition. -/
theorem nnreal_toMeasure_measurable_of_prefix_counts
    {Ω : Type*} [MeasurableSpace Ω] (Ξ : Ω → PointMeasure ℝ≥0)
    (hcounts : ∀ b : ℝ≥0,
      Measurable (fun ω => (Ξ ω).count ℝ≥0 (nnrealPrefixWindow b))) :
    Measurable (fun ω => (Ξ ω).toMeasure) := by
  have hp (b : ℝ≥0) : Measurable (fun ω => (Ξ ω).toMeasure (Iic b)) := by
    have h := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hcounts b)
    simpa only [Function.comp_def, ← PointMeasure.count_spec, nnrealPrefixWindow] using h
  have hr (b : ℝ≥0) : Measurable (fun ω => (Ξ ω).toMeasure.restrict (Iic b)) := by
    let (ω : Ω) : IsFiniteMeasure ((Ξ ω).toMeasure.restrict (Iic b)) :=
      isFiniteMeasure_restrict.mpr
        (window_measure_lt_top ℝ≥0 (Ξ ω).toMeasure (nnrealPrefixWindow b)).ne
    apply Measurable.measure_of_isPiSystem (S := range (Iic : ℝ≥0 → Set ℝ≥0))
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
    · exact isPiSystem_Iic
    · rintro s ⟨a, rfl⟩
      simpa only [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic] using hp (min a b)
    · simpa only [Measure.restrict_apply_univ] using hp b
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm (n : ℕ) : Measurable (fun ω => (Ξ ω).toMeasure (s ∩ Iic (n : ℝ≥0))) := by
    simpa only [Function.comp_def, Measure.restrict_apply hs] using
      (Measure.measurable_coe hs).comp (hr n)
  have hcover : ⋃ n : ℕ, Iic (n : ℝ≥0) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  have he (ω : Ω) : (Ξ ω).toMeasure s =
      ⨆ n : ℕ, (Ξ ω).toMeasure (s ∩ Iic (n : ℝ≥0)) := by
    rw [← Monotone.measure_iUnion (fun i j hij =>
      inter_subset_inter_right s (Iic_subset_Iic.mpr (Nat.cast_le.mpr hij)))]
    rw [← inter_iUnion, hcover, inter_univ]
  simp_rw [he]
  exact Measurable.iSup hm

/-- Exact prefix-count reconstruction once the genuine vague space has been
proved second countable. No standard-Borel or measurable-embedding assumption
is substituted for that missing topology result. -/
theorem nnreal_aemeasurable_of_prefix_counts
    [SecondCountableTopology (PointMeasure ℝ≥0)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure ℝ≥0)
    (hcounts : ∀ b : ℝ≥0,
      AEMeasurable (fun ω => (Ξ ω).count ℝ≥0 (nnrealPrefixWindow b)) μ) :
    AEMeasurable Ξ μ := by
  apply pointMeasure_aemeasurable_of_nullMeasurable_toMeasure μ Ξ
  exact @nnreal_toMeasure_measurable_of_prefix_counts (NullMeasurableSpace Ω μ) _ Ξ
    (fun b => (hcounts b).nullMeasurable.measurable')

/-- Measurable measure families from a generating pi-system and a fixed
countable cover by finite-measure members of that system. -/
theorem measurable_measure_of_generating_cover
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (m : A → Measure X) (S : Set (Set X))
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (W : ℕ → Set X) (hW : ∀ n, W n ∈ S) (hcover : ⋃ n, W n = univ)
    (hfinite : ∀ a n, m a (W n) < ∞)
    (hbasic : ∀ s ∈ S, Measurable (fun a => m a s)) : Measurable m := by
  have hsmeas : ∀ s ∈ S, MeasurableSet s := by
    intro s hs
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  have hr (n : ℕ) : Measurable (fun a => (m a).restrict (W n)) := by
    let (a : A) : IsFiniteMeasure ((m a).restrict (W n)) :=
      isFiniteMeasure_restrict.mpr (hfinite a n).ne
    apply Measurable.measure_of_isPiSystem hgen hpi
    · intro s hs
      simp_rw [Measure.restrict_apply (hsmeas s hs)]
      by_cases hne : (s ∩ W n).Nonempty
      · exact hbasic _ (hpi s hs (W n) (hW n) hne)
      · simp only [not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact measurable_const
    · simpa only [Measure.restrict_apply_univ] using hbasic (W n) (hW n)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hd (n : ℕ) : MeasurableSet (disjointed W n) :=
    MeasurableSet.disjointed (fun n => hsmeas _ (hW n)) n
  have hm (n : ℕ) : Measurable (fun a => m a (s ∩ disjointed W n)) := by
    have h := (Measure.measurable_coe (hs.inter (hd n))).comp (hr n)
    have hsub : (s ∩ disjointed W n) ∩ W n = s ∩ disjointed W n :=
      inter_eq_left.mpr (inter_subset_right.trans (disjointed_subset W n))
    simpa only [Function.comp_def, Measure.restrict_apply (hs.inter (hd n)), hsub] using h
  have he (a : A) : m a s = ∑' n : ℕ, m a (s ∩ disjointed W n) := by
    rw [← measure_iUnion (fun i j hij =>
      ((disjoint_disjointed W) hij).mono inter_subset_right inter_subset_right)
      (fun n => hs.inter (hd n))]
    rw [← inter_iUnion, iUnion_disjointed, hcover, inter_univ]
  simp_rw [he]
  exact Measurable.tsum hm

variable [BorelSpace E]

theorem continuityWindowBasis_borel_generated
    (ν : Measure E) (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R) :
    ‹MeasurableSpace E› = MeasurableSpace.generateFrom
      (RelCompactBorelWindow.carrier '' R) := by
  apply le_antisymm
  · apply le_trans (BorelSpace.measurable_eq (α := E)).le
    apply MeasurableSpace.generateFrom_le
    intro U hU
    have he : U = ⋃ B ∈ R, ⋃ (_h : B.carrier ⊆ U), B.carrier := by
      ext x
      constructor
      · intro hx
        obtain ⟨F, hFR, hK, hFU⟩ := hR.localApproximation {x} U isCompact_singleton hU
          (singleton_subset_iff.mpr hx)
        have hxF := interior_subset (hK (mem_singleton x))
        simp only [mem_iUnion] at hxF ⊢
        obtain ⟨B, hBF, hxB⟩ := hxF
        refine ⟨B, hFR B hBF, ?_, hxB⟩
        intro y hy
        apply hFU
        simp only [mem_iUnion]
        exact ⟨B, hBF, hy⟩
      · simp only [mem_iUnion]
        rintro ⟨B, _, hBU, hxB⟩
        exact hBU hxB
    rw [he]
    apply MeasurableSet.biUnion hR.countable
    intro B hB
    apply MeasurableSet.iUnion
    intro _
    exact MeasurableSpace.measurableSet_generateFrom ⟨B, hB, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨B, _, rfl⟩
    exact B.measurableSet

theorem pointMeasure_toMeasure_measurable_of_basis_counts
    {Ω : Type*} [MeasurableSpace Ω] (Ξ : Ω → PointMeasure E)
    (ν : Measure E) (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, Measurable (fun ω => (Ξ ω).count E B)) :
    Measurable (fun ω => (Ξ ω).toMeasure) := by
  obtain ⟨B₀, hB₀, _⟩ := hR.empty_mem
  obtain ⟨B, hB⟩ := hR.countable.exists_eq_range ⟨B₀, hB₀⟩
  have hBR (n : ℕ) : B n ∈ R := by rw [hB]; exact mem_range_self n
  have hpi : IsPiSystem (RelCompactBorelWindow.carrier '' R) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    obtain ⟨C, hC, hAB⟩ := hR.intersection A hA B hB
    exact ⟨C, hC, hAB⟩
  have hcover : ⋃ n, (B n).carrier = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨F, hFR, hK, _⟩ := hR.localApproximation {x} univ isCompact_singleton
      isOpen_univ (subset_univ _)
    have hxF := interior_subset (hK (mem_singleton x))
    simp only [mem_iUnion] at hxF ⊢
    obtain ⟨A, hAF, hxA⟩ := hxF
    have hAR := hFR A hAF
    rw [hB] at hAR
    obtain ⟨n, rfl⟩ := hAR
    exact ⟨n, hxA⟩
  apply measurable_measure_of_generating_cover (fun ω => (Ξ ω).toMeasure)
    (RelCompactBorelWindow.carrier '' R)
    (continuityWindowBasis_borel_generated ν R hR) hpi (fun n => (B n).carrier)
    (fun n => ⟨B n, hBR n, rfl⟩) hcover
  · intro ω n
    exact window_measure_lt_top E (Ξ ω).toMeasure (B n)
  · rintro s ⟨A, hA, rfl⟩
    have h := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hcounts A hA)
    simpa only [Function.comp_def, ← PointMeasure.count_spec] using h

/-- The exact general basis-count reconstruction, conditional only on a
proved second-countability instance for the genuine point-measure topology. -/
theorem pointMeasure_aemeasurable_of_basis_counts
    [SecondCountableTopology (PointMeasure E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure E)
    (ν : Measure E) (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, AEMeasurable (fun ω => (Ξ ω).count E B) μ) :
    AEMeasurable Ξ μ := by
  apply pointMeasure_aemeasurable_of_nullMeasurable_toMeasure μ Ξ
  exact @pointMeasure_toMeasure_measurable_of_basis_counts E _ _ _
    (NullMeasurableSpace Ω μ) _ Ξ ν R hR
    (fun B hB => (hcounts B hB).nullMeasurable.measurable')

end WP.Probability.CountReconstruction
