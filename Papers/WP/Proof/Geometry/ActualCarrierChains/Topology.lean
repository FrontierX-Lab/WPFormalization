import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Relation

noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierChains
open Set

/-- A locally finite closed cover with nonempty members and connected
union has a genuinely connected finite-intersection-chain graph. Reachable
and nonreachable subfamilies form disjoint closed unions otherwise. -/
theorem finite_intersection_chains_of_locallyFinite_closed
    {X : Type u} [TopologicalSpace X] {I : Type v} (f : I → Set X)
    (hf : LocallyFinite f) (hc : ∀ i, IsClosed (f i)) (hne : ∀ i, (f i).Nonempty)
    (hs : IsPreconnected (⋃ i, f i)) (i j : I) :
    Relation.ReflTransGen (fun i j => (f i ∩ f j).Nonempty) i j := by
  by_contra hij
  let R : I → Prop := fun k => Relation.ReflTransGen (fun i j => (f i ∩ f j).Nonempty) i k
  let A : Set X := ⋃ k : {k : I // R k}, f k.val
  let B : Set X := ⋃ k : {k : I // ¬R k}, f k.val
  have hA : IsClosed A :=
    (hf.comp_injective (g := fun k : {k : I // R k} => k.val) Subtype.val_injective).isClosed_iUnion
      (fun k => hc k.val)
  have hB : IsClosed B :=
    (hf.comp_injective (g := fun k : {k : I // ¬R k} => k.val) Subtype.val_injective).isClosed_iUnion
      (fun k => hc k.val)
  have hcover : (⋃ k, f k) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hr : R k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
  obtain ⟨x, hx⟩ := hne i
  have hexA : ((⋃ k, f k) ∩ A).Nonempty :=
    ⟨x, mem_iUnion.mpr ⟨i, hx⟩, mem_iUnion.mpr ⟨⟨i, Relation.ReflTransGen.refl⟩, hx⟩⟩
  obtain ⟨y, hy⟩ := hne j
  have hexB : ((⋃ k, f k) ∩ B).Nonempty :=
    ⟨y, mem_iUnion.mpr ⟨j, hy⟩, mem_iUnion.mpr ⟨⟨j, hij⟩, hy⟩⟩
  obtain ⟨z, _, hzA, hzB⟩ := isPreconnected_closed_iff.mp hs A B hA hB hcover hexA hexB
  obtain ⟨k, hzk⟩ := mem_iUnion.mp hzA
  obtain ⟨l, hzl⟩ := mem_iUnion.mp hzB
  exact l.property (k.property.tail ⟨z, hzk, hzl⟩)

end WP.V5.Stage1.CarrierChains
