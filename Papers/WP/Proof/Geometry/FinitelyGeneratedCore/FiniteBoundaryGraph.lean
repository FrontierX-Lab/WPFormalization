import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.MarkedBoundaryArcGaps
import Papers.WP.Proof.Topology.FiniteNativeGraphQuotient

/-! The actual compact frontier carries a finite graph from its marked arc gaps. -/

noncomputable section

open Set Topology

namespace WP.V5.Stage1.FGCore

open WP.Topology.RationalNativeGraph

/-- Subdividing a finite cover by embedded open arcs produces a genuine
finite graph in the same topological space, with distinct ends on each
embedded closed edge. -/
theorem finite_interval_cover_has_native_graph {X ι : Type} [TopologicalSpace X]
    [T2Space X] [Finite ι] (a : ι → C(unitInterval,X))
    (hInj : ∀ i, Function.Injective (a i))
    (hOpen : ∀ i, IsOpen (a i '' Ioo (0 : unitInterval) 1))
    (hCover : ⋃ i, a i '' Ioo (0 : unitInterval) 1 = univ) :
    ∃ (V J : Type) (_ : Finite V) (_ : Finite J) (d : Data X V J),
      d.carrier = univ ∧ ∀ j, Function.Injective (d.arc j) := by
  classical
  let M := range (fun i => a i 0) ∪ range (fun i => a i 1)
  have hM : M.Finite := (finite_range _).union (finite_range _)
  let Y : Set X := Mᶜ
  let J := ConnectedComponents Y
  let : Finite M := hM
  have hB (i : ι) := finite_gap_family_in_embedded_arc (a i) (hInj i) (hOpen i) M hM
    (Or.inl (mem_range_self i)) (Or.inr (mem_range_self i))
  choose L hL b hb hGap using hB
  let (i : ι) : Finite (L i) := hL i
  have hAll (x : Y) : ∃ p : Sigma L, x.val ∈ b p.1 p.2 '' Ioo (0 : unitInterval) 1 := by
    have hx : x.val ∈ ⋃ i, a i '' Ioo (0 : unitInterval) 1 := hCover.symm ▸ mem_univ _
    obtain ⟨i,t,ht,rfl'⟩ := mem_iUnion.mp hx
    have hNot : a i t ∉ M := rfl'.symm ▸ x.property
    obtain ⟨j,hJ⟩ := hGap i t hNot
    exact ⟨⟨i,j⟩,rfl' ▸ hJ⟩
  let med : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hMed : med ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1
    norm_num
  let base (p : Sigma L) : Y := ⟨b p.1 p.2 med,
    disjoint_left.mp (hb p.1 p.2).2.2.2.2 ⟨med,hMed,rfl⟩⟩
  let cls (p : Sigma L) : J := base p
  have hComp (p : Sigma L) (y : Y) :
      y.val ∈ b p.1 p.2 '' Ioo (0 : unitInterval) 1 ↔ (y : J) = cls p := by
    obtain ⟨_,hB0,hB1,hO,hD⟩ := hb p.1 p.2
    have hEq := embedded_marked_arc_interior_is_component M (b p.1 p.2) hB0 hB1 hO hD
      (q := (base p).val) ⟨med,hMed,rfl⟩
    rw [←hEq,connectedComponentIn_eq_image (base p).property,ConnectedComponents.coe_eq_coe']
    constructor
    · rintro ⟨q,hq,he⟩
      exact (Subtype.ext he) ▸ hq
    · intro hy
      exact ⟨y,hy,rfl⟩
  have hSurj : Function.Surjective cls := by
    intro j
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
    obtain ⟨p,hp⟩ := hAll x
    exact ⟨p,((hComp p x).mp hp).symm⟩
  let : Finite J := Finite.of_surjective cls hSurj
  let pick (j : J) : Sigma L := (hSurj j).choose
  have hpick (j : J) : cls (pick j) = j := (hSurj j).choose_spec
  let e (j : J) := b (pick j).1 (pick j).2
  have hC (j : J) (y : Y) :
      y.val ∈ e j '' Ioo (0 : unitInterval) 1 ↔ (y : J) = j := by
    change y.val ∈ b (pick j).1 (pick j).2 '' Ioo (0 : unitInterval) 1 ↔ (y : J) = j
    rw [hComp,hpick]
  have hE (j : J) := hb (pick j).1 (pick j).2
  let d : Data X M J := {
    carrier := univ
    vertex := Subtype.val
    arc j := e j
    vertex_injective := Subtype.val_injective
    arc_continuous j := (e j).continuous
    endpoints j := ⟨⟨⟨_,(hE j).2.1⟩,rfl⟩,⟨⟨_,(hE j).2.2.1⟩,rfl⟩⟩
    fibers := by
      intro i j s t ht0 ht1 he
      have ht : t ∈ Ioo (0 : unitInterval) 1 := ⟨ht0,ht1⟩
      have hy : e j t ∈ Y := disjoint_left.mp (hE j).2.2.2.2 ⟨t,ht,rfl⟩
      have hs0 : s ≠ 0 := fun h => hy (he ▸ (h.symm ▸ (hE i).2.1))
      have hs1 : s ≠ 1 := fun h => hy (he ▸ (h.symm ▸ (hE i).2.2.1))
      have hs : s ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne s.property.1 hs0.symm,lt_of_le_of_ne s.property.2 hs1⟩
      let y : Y := ⟨e j t,hy⟩
      have hi := (hC i y).mp ⟨s,hs,he⟩
      have hj := (hC j y).mp ⟨t,ht,rfl⟩
      have hIJ : i = j := hi.symm.trans hj
      refine ⟨hIJ,(hE i).1 ?_⟩
      exact he.trans (congrArg (fun k => e k t) hIJ).symm
    avoids := by
      intro j t ht0 ht1 ht
      obtain ⟨v,hv⟩ := ht
      exact disjoint_left.mp (hE j).2.2.2.2 ⟨t,⟨ht0,ht1⟩,rfl⟩ (hv ▸ v.property)
    cover := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ M
      · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
      · let y : Y := ⟨x,hx⟩
        obtain ⟨t,_,ht⟩ := (hC (y : J) y).mpr rfl
        exact Or.inr (mem_iUnion.mpr ⟨(y : J),t,ht⟩) }
  exact ⟨M,J,inferInstance,inferInstance,d,rfl,fun j => (hE j).1⟩

end WP.V5.Stage1.FGCore
