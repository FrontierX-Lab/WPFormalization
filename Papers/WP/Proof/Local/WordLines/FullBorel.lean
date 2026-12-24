import Papers.WP.Proof.Local.WordLines.CoreEvent
import Papers.WP.Proof.Local.BasedCarrier.BasedWordBudget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.WordGraphBorel WP.V5.Local.DeckPathBorel WP.V5.Local.TupleAnnular WP.V5.Stage1

/-- FULL joint component/core-support Borel theorem on actual measurable
families of nonannular PSL groups and actual group-valued tuples. Only normal
same-group core-interior and membership conditions occur; no full-support,
selector, measurable-family or statistical conclusion is a premise.

Coherent lift and primitive word roots are chosen ONLY pointwise inside the
proof from the previously registered ordinary existence results. Nothing
asserts these choices are measurable, and the resulting Borel path event
contains no such choices. All j : Nat, including zero, are retained. -/
theorem measurableSet_componentCoreFull_of_measurable {S : Type*} [MeasurableSpace S]
    {j : ℕ} (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (a : S → (Fin j → PSL2)) (ha : Measurable a)
    (hmem : ∀ s i, a s i ∈ (Gamma s).val.group)
    (hInt : ∀ s, (interior (CoreCover.coreDomain (Gamma s).val.group)).Nonempty) :
    MeasurableSet {s | componentCoreFull (Gamma s) (shortBasedWords (a s))} := by
  have he : {s | componentCoreFull (Gamma s) (shortBasedWords (a s))} =
      ⋃ i : ShortWordIndex j, {s | IsAxial (shortWordAt (a s) i) ∧
        ∀ g : PSL2, g ∈ (Gamma s).val.group →
          Relation.ReflTransGen (deckEdge Prod.fst (wordAxisEdge j) (Gamma s,a s)) (i,1) (i,g)} := by
    ext s
    let l := CoherentLift.classicalLift (Deck (Gamma s)) (Gamma s).property.2
    obtain ⟨D⟩ := exists_wordRootFamily (Gamma s) (shortBasedWords (a s))
      (shortBasedWords_mem_group (a s) (Gamma s).val.group (hmem s))
    simpa only [mem_ofPred_eq,mem_iUnion] using
      (componentCoreFull_iff_wordAxisPaths (Gamma s) l (a s) D (hInt s))
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_all_basedWordAxisChains j i).preimage (hGamma.prodMk ha)

/-- Nonannular core groups are the actual subgroup subtype with nonempty
core interior. Its sigma algebra is the induced one; no unproved claim that
the locus is globally Borel or standard Borel is made. -/
abbrev CoreGroup := {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty}

/-- The actual same-group tuple membership locus is Borel on this carrier. -/
theorem measurableSet_coreGroup_tuple_membership (j : ℕ) :
    MeasurableSet {p : CoreGroup × (Fin j → PSL2) | ∀ i, p.2 i ∈ p.1.val.val.group} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_deckMembership.preimage
    ((measurable_subtype_coe.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- The FULL actual support event is Borel relative to the exact group-tuple
locus, rather than an arbitrary supplied support function or type decoder. -/
theorem measurableSet_actual_group_tuple_fullSupport (j : ℕ) :
    MeasurableSet {p : CoreGroup × (Fin j → PSL2) |
      (∀ i, p.2 i ∈ p.1.val.val.group) ∧
      componentCoreFull p.1.val (shortBasedWords p.2)} := by
  let E : Set (CoreGroup × (Fin j → PSL2)) := {p | ∀ i, p.2 i ∈ p.1.val.val.group}
  have hE : MeasurableSet E := measurableSet_coreGroup_tuple_membership j
  have hGamma : Measurable (fun p : E => p.val.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
  have ha : Measurable (fun p : E => p.val.2) := measurable_snd.comp measurable_subtype_coe
  have hfull := measurableSet_componentCoreFull_of_measurable (fun p : E => p.val.1.val) hGamma
    (fun p : E => p.val.2) ha (fun p => p.property) (fun p => p.val.1.property)
  have himage := (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr hfull
  convert himage using 1
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    exact ⟨⟨p,hp⟩,hf,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,hq⟩

end WP.V5.Local.WordLines
