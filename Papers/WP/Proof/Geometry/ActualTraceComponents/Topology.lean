import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Connected.Basic

/-! Pure own topology for the actual collar inclusion. No manifold or
complement-classification premise is introduced. -/
noncomputable section
universe u v w
namespace WP.V5.Stage1.TraceComponents
open Set _root_.Topology

/-- A closed region remains closed after removing an arbitrary common set.
The complete residual inclusion is a genuine closed embedding. -/
theorem residual_inclusion_isClosedEmbedding {X : Type u} [TopologicalSpace X]
    (R J : Set X) (hR : IsClosed R) :
    IsClosedEmbedding (fun p : {p : R | p.val ∉ J} =>
      (⟨p.val.val,p.property⟩ : {q : X | q ∉ J})) := by
  let f := fun p : {p : R | p.val ∉ J} => (⟨p.val.val,p.property⟩ : {q : X | q ∉ J})
  have hg : IsEmbedding (Subtype.val : {q : X | q ∉ J} → X) := .subtypeVal
  have hf : IsEmbedding f := hg.of_comp_iff.mp
    ((IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : R → X)).comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : {p : R | p.val ∉ J} → R)))
  refine ⟨hf,?_⟩
  have he : Set.range f = (Subtype.val : {q : X | q ∉ J} → X) ⁻¹' R := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact q.val.property
    · intro hp
      exact ⟨⟨⟨p.val,hp⟩,p.property⟩,rfl⟩
  rw [he]
  exact hR.preimage continuous_subtype_val

/-- An ORIGINAL label slice is closed embedded in the full collar product. -/
theorem collar_slice_isClosedEmbedding {I : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace I] [T1Space I] [TopologicalSpace Y] [TopologicalSpace T] (a : I) :
    IsClosedEmbedding (fun p : Y × T => ((a,p.1),p.2)) := by
  have h : IsClosedEmbedding (Prod.mk a : Y → I × Y) := by
    refine ⟨isEmbedding_prodMkRight a,?_⟩
    have he : Set.range (Prod.mk a : Y → I × Y) = Prod.fst ⁻¹' ({a} : Set I) := by
      ext p
      constructor
      · rintro ⟨y,hy⟩
        change p.1 = a
        exact (congrArg Prod.fst hy).symm
      · intro hp
        change p.1 = a at hp
        exact ⟨p.2,Prod.ext hp.symm rfl⟩
    rw [he]
    exact isClosed_singleton.preimage continuous_fst
  exact h.prodMap IsClosedEmbedding.id

end WP.V5.Stage1.TraceComponents
