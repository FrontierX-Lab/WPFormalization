import Papers.WP.Proof.RandomGeometry.V5BCNative.PackedTrace.Readout

/-! A small product/coproduct measurability bridge for the existing
countable BC shape carriers. No new probability space is introduced. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.PackedTrace
open MeasureTheory Set

lemma sigma_inclusion_embedding {I : Type*} {B : I → Type*}
    [m : ∀ i,MeasurableSpace (B i)] (i : I) :
    MeasurableEmbedding (Sigma.mk i : B i → Sigma B) where
  injective := sigma_mk_injective
  measurable := WP.V5.BC.measurable_sigma_inclusion i
  measurableSet_image' := by
    intro s hs
    change MeasurableSet[⨅ j,(m j).map (Sigma.mk j)] (Sigma.mk i '' s)
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((Sigma.mk j) ⁻¹' (Sigma.mk i '' s))
    by_cases hj : j=i
    · subst j
      simpa only [sigma_mk_injective.preimage_image] using hs
    · have he : (Sigma.mk j) ⁻¹' (Sigma.mk i '' s)=∅ := by
        ext x
        constructor
        · rintro ⟨y,_hy,hxy⟩
          exact (hj (congrArg Sigma.fst hxy).symm).elim
        · intro hx;exact hx.elim
      rw [he]
      exact MeasurableSet.empty

/-- Countably many actual shape fibres suffice for joint Borel readout on
Code × Sigma(coordinates). Unlike separate measurability this is joint. -/
theorem measurable_prod_sigma_sections {I A C : Type*} {B : I → Type*}
    [Countable I] [MeasurableSpace A] [∀ i,MeasurableSpace (B i)] [MeasurableSpace C]
    (f : A × Sigma B → C)
    (hf : ∀ i,Measurable (fun q : A × B i => f (q.1,⟨i,q.2⟩))) : Measurable f := by
  intro s hs
  let E := fun i (q : A × B i) => (q.1,(⟨i,q.2⟩ : Sigma B))
  have hE : ∀ i,MeasurableEmbedding (E i) := fun i =>
    MeasurableEmbedding.id.prodMap (sigma_inclusion_embedding i)
  have hi : ∀ i,MeasurableSet (E i '' ((fun q : A × B i => f (q.1,⟨i,q.2⟩)) ⁻¹' s)) :=
    fun i => (hE i).measurableSet_image' (hf i hs)
  have he : f ⁻¹' s=⋃ i,E i '' ((fun q : A × B i => f (q.1,⟨i,q.2⟩)) ⁻¹' s) := by
    ext q
    constructor
    · rcases q with ⟨a,⟨i,x⟩⟩
      intro hq
      exact mem_iUnion.mpr ⟨i,⟨(a,x),hq,rfl⟩⟩
    · intro hq
      obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hq
      subst q
      exact hy
  rw [he]
  exact MeasurableSet.iUnion hi

end WP.V5.Brownian.BC.PackedTrace
