import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd

/-! OWN universal gluing along two actual closed covers. Every input will
be supplied by explicit disk/annulus standard coordinates and the actual
outer/inner embeddings; no ordinary topology input is assumed. -/
noncomputable section
universe u v w x
namespace WP.V5.Stage1.TraceModels
open Set _root_.Topology Function

/-- Two proved closed embedded models with exactly the same cross-fibres
induce a genuine homeomorphism of the whole covered source to the whole
actual target union, retaining both full model maps pointwise. -/
theorem closed_cover_gluing {A : Type u} {B : Type v} {Y : Type w} {X : Type x}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace X]
    (g : A → Y) (h : B → Y) (hg : IsClosedEmbedding g) (hh : IsClosedEmbedding h)
    (hcover : Set.range g ∪ Set.range h = univ)
    (p : C(A,X)) (m : C(B,X)) (hp : IsClosedEmbedding p) (hm : IsClosedEmbedding m)
    (hc : ∀ a b,g a = h b ↔ p a = m b) :
    ∃ E : Y ≃ₜ (Set.range p ∪ Set.range m : Set X),
      (∀ a,(E (g a)).val = p a) ∧ (∀ b,(E (h b)).val = m b) := by
  let q : A ⊕ B → Y := Sum.elim g h
  let v : A ⊕ B → X := Sum.elim p m
  have hq : Surjective q := by
    intro y
    have hy : y ∈ Set.range g ∪ Set.range h := hcover.symm ▸ mem_univ y
    rcases hy with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨Sum.inl a,ha⟩
    · exact ⟨Sum.inr b,hb⟩
  have hfibre : ∀ a b,q a = q b ↔ v a = v b := by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact ⟨fun e => congrArg p (hg.injective e),fun e => congrArg g (hp.injective e)⟩
      | inr b => exact hc a b
    | inr a =>
      cases b with
      | inl b => exact ⟨fun e => ((hc b a).mp e.symm).symm,fun e => ((hc b a).mpr e.symm).symm⟩
      | inr b =>
        exact ⟨fun e => congrArg m (hh.injective e),fun e => congrArg h (hm.injective e)⟩
  let f : Y → X := fun y => v (surjInv hq y)
  have hfactor : ∀ a,f (q a) = v a := by
    intro a
    exact (hfibre _ _).mp (surjInv_eq hq (q a))
  have hqcont : Continuous q := hg.continuous.sumElim hh.continuous
  have hqclosed : IsClosedMap q := hg.isClosedMap.sumElim hh.isClosedMap
  have hvcont : Continuous v := p.continuous.sumElim m.continuous
  have hvclosed : IsClosedMap v := hp.isClosedMap.sumElim hm.isClosedMap
  have hfcont : Continuous f := (hqclosed.isQuotientMap hqcont hq).continuous_iff.mpr (by
    have he : f ∘ q = v := funext hfactor
    rw [he]
    exact hvcont)
  have hfclosed : IsClosedMap f := by
    intro K hK
    have he : f '' K = v '' (q ⁻¹' K) := by
      ext x
      constructor
      · rintro ⟨y,hy,hx⟩
        exact ⟨surjInv hq y,by simpa only [mem_preimage,surjInv_eq] using hy,hx⟩
      · rintro ⟨a,ha,hx⟩
        exact ⟨q a,ha,(hfactor a).trans hx⟩
    rw [he]
    exact hvclosed _ (hK.preimage hqcont)
  have hfinj : Injective f := by
    intro y z e
    have he := (hfibre (surjInv hq y) (surjInv hq z)).mpr e
    simpa only [surjInv_eq] using he
  have hrange : Set.range f = Set.range p ∪ Set.range m := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      cases he : surjInv hq y with
      | inl a => exact Or.inl ⟨a,by change p a = v (surjInv hq y); rw [he];rfl⟩
      | inr b => exact Or.inr ⟨b,by change m b = v (surjInv hq y); rw [he];rfl⟩
    · rintro (⟨a,rfl⟩ | ⟨b,rfl⟩)
      · exact ⟨g a,hfactor (Sum.inl a)⟩
      · exact ⟨h b,hfactor (Sum.inr b)⟩
  let E := (IsClosedEmbedding.of_continuous_injective_isClosedMap hfcont hfinj hfclosed).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)
  exact ⟨E,(fun a => hfactor (Sum.inl a)),fun b => hfactor (Sum.inr b)⟩

end WP.V5.Stage1.TraceModels
