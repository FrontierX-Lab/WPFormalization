import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Convergence

/-! Standard Borel proofs for the actual countable decorated-tree carriers.
No new measurable structure is installed on the carriers: their existing
sigma/product/subtype measurable spaces are retained. -/
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

/-- The existing countable sigma measurable space is the Borel space of
the topological disjoint union of compatible Polish fiber topologies. -/
theorem countableSigma_standardBorel {I : Type*} [Countable I]
    {B : I → Type*} [∀ i, MeasurableSpace (B i)]
    [∀ i, StandardBorelSpace (B i)] : StandardBorelSpace (Sigma B) := by
  letI := fun i => upgradeStandardBorel (B i)
  have hPolish : PolishSpace (Sigma B) := inferInstance
  have hBorel : BorelSpace (Sigma B) := by
    constructor
    apply le_antisymm
    · intro A hA
      have hsec : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' A) :=
        fun i => WP.V5.BC.measurable_sigma_inclusion i hA
      letI : MeasurableSpace (Sigma B) := borel (Sigma B)
      letI : BorelSpace (Sigma B) := ⟨rfl⟩
      rw [← iUnion_image_preimage_sigma_mk_eq_self A]
      apply MeasurableSet.iUnion
      intro i
      exact ((continuous_sigmaMk (i := i)).measurableEmbedding
        sigma_mk_injective).measurableSet_image.mpr (hsec i)
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro i
      exact (hA.preimage continuous_sigmaMk).measurableSet
  exact ⟨⟨inferInstance, hBorel, hPolish⟩⟩

/-- Binary sums use their original coproduct measurable space. -/
theorem sum_standardBorel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] : StandardBorelSpace (A ⊕ B) := by
  letI := upgradeStandardBorel A
  letI := upgradeStandardBorel B
  have hPolish : PolishSpace (A ⊕ B) := inferInstance
  have hBorel : BorelSpace (A ⊕ B) := by
    constructor
    apply le_antisymm
    · intro S hS
      have hl := hS.1
      have hr := hS.2
      letI : MeasurableSpace (A ⊕ B) := borel (A ⊕ B)
      letI : BorelSpace (A ⊕ B) := ⟨rfl⟩
      have hli := ((continuous_inl : Continuous (@Sum.inl A B)).measurableEmbedding
        Sum.inl_injective).measurableSet_image.mpr hl
      have hri := ((continuous_inr : Continuous (@Sum.inr A B)).measurableEmbedding
        Sum.inr_injective).measurableSet_image.mpr hr
      have hU : Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) = S := by
        ext x
        cases x <;> simp
      rw [← hU]
      exact hli.union hri
    · apply MeasurableSpace.generateFrom_le
      intro S hS
      exact ⟨(hS.preimage continuous_inl).measurableSet,
        (hS.preimage continuous_inr).measurableSet⟩
  exact ⟨⟨inferInstance, hBorel, hPolish⟩⟩

instance triangle_standardBorel : StandardBorelSpace Triangle :=
  triangleRegion_measurable.standardBorel

instance finiteTree_standardBorel : StandardBorelSpace FiniteTree :=
  countableSigma_standardBorel

instance patchRootMark_standardBorel (p : PatchShape) : StandardBorelSpace (PatchRootMark p) :=
  countableSigma_standardBorel

instance rootDecoration_standardBorel : StandardBorelSpace RootDecoration :=
  countableSigma_standardBorel

instance completeDecoration_standardBorel : StandardBorelSpace CompleteDecoration := by
  haveI (p : PatchShape) : StandardBorelSpace (Σ I : BlackPort p, OtherChildren p I) :=
    countableSigma_standardBorel
  exact countableSigma_standardBorel

instance completeWithCemetery_standardBorel : StandardBorelSpace CompleteWithCemetery :=
  sum_standardBorel

end WP.V5.Brownian.BC.RootTV
