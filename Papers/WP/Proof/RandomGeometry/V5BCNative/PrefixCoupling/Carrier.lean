import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.RawMeasure
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! Standard Borel structure of the literal finite-dimensional angle-cell
coding. The full side trees, both orientations and cemetery are retained. -/
noncomputable section
open MeasureTheory MeasurableSpace Set
namespace WP.V5.Brownian.BC.NativePrefixCoupling
open Common Common.Followup

/-- The already used coproduct measurable structure equals the Borel sets of
the actual countable disjoint union of finite-dimensional angle cells. -/
instance finiteTree_borel : BorelSpace FiniteTree := by
  constructor
  apply le_antisymm
  · intro A hA
    have hc (s : Shape) : MeasurableSet (Sigma.mk s ⁻¹' A) :=
      (measurableSet_iInf.mp hA) s
    change MeasurableSet[borel FiniteTree] A
    let : MeasurableSpace FiniteTree := borel FiniteTree
    let : BorelSpace FiniteTree := ⟨rfl⟩
    have he : A = ⋃ s : Shape, Sigma.mk s '' (Sigma.mk s ⁻¹' A) := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.1, ⟨z.2, hz, rfl⟩⟩
      · intro hz
        obtain ⟨s,x,hx,he⟩ := mem_iUnion.mp hz
        exact he ▸ hx
    rw [he]
    exact MeasurableSet.iUnion fun s =>
      (Topology.IsOpenEmbedding.sigmaMk (i := s)).measurableEmbedding.measurableSet_image.mpr (hc s)
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    exact measurableSet_iInf.mpr fun s => (isOpen_sigma_iff.mp hA s).measurableSet

instance finiteTree_standardBorel : StandardBorelSpace FiniteTree := by
  unfold FiniteTree
  infer_instance

instance spineStep_standardBorel : StandardBorelSpace SpineStep := by
  unfold SpineStep
  infer_instance

instance prefixData_standardBorel (h : ℕ) : StandardBorelSpace (PrefixData h) := by
  unfold PrefixData
  infer_instance

/-- The actual cemetery/live sum keeps its original measurable structure.
The natural coproduct topology is Polish with the same Borel sets. -/
instance fullPrefixCarrier_standardBorel (h : ℕ) : StandardBorelSpace (FullPrefixCarrier h) := by
  have : BorelSpace (FullPrefixCarrier h) := by
    constructor
    apply le_antisymm
    · intro A hA
      have hl := (measurableSet_sum_iff.mp hA).1
      have hr := (measurableSet_sum_iff.mp hA).2
      change MeasurableSet[borel (FullPrefixCarrier h)] A
      let : MeasurableSpace (FullPrefixCarrier h) := borel (FullPrefixCarrier h)
      let : BorelSpace (FullPrefixCarrier h) := ⟨rfl⟩
      have he : A = Sum.inl '' (Sum.inl ⁻¹' A) ∪ Sum.inr '' (Sum.inr ⁻¹' A) := by
        ext z
        constructor
        · intro hz
          cases z with
          | inl x => exact Or.inl ⟨x,hz,rfl⟩
          | inr x => exact Or.inr ⟨x,hz,rfl⟩
        · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩) <;> exact he ▸ hx
      rw [he]
      exact ((Topology.IsOpenEmbedding.inl).measurableEmbedding.measurableSet_image.mpr hl).union
        ((Topology.IsOpenEmbedding.inr).measurableEmbedding.measurableSet_image.mpr hr)
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      exact measurableSet_sum_iff.mpr
        ⟨(isOpen_sum_iff.mp hA).1.measurableSet, (isOpen_sum_iff.mp hA).2.measurableSet⟩
  have : PolishSpace (FullPrefixCarrier h) := by
    constructor
  infer_instance

/-- Equality of full codes, rather than just terminal angles or mass counts,
is a measurable event on the actual product state space. -/
theorem measurableSet_fullPrefix_equal (h : ℕ) :
    MeasurableSet {p : FullPrefixCarrier h × FullPrefixCarrier h | p.1 = p.2} := by
  exact measurableSet_eq_fun measurable_fst measurable_snd

end WP.V5.Brownian.BC.NativePrefixCoupling
