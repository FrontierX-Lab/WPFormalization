import Papers.WP.Proof.Geometry.FiniteNativeGraphCW
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set unitInterval _root_.Topology

namespace WP.Topology.RationalNativeGraph

/-- Only the original native graph data and hypotheses, not any homotopy/comparison input. -/
structure Data (X V J : Type) [TopologicalSpace X] where
  carrier : Set X
  vertex : V → X
  arc : J → I → X
  vertex_injective : Function.Injective vertex
  arc_continuous : ∀ j, Continuous (arc j)
  endpoints : ∀ j, arc j 0 ∈ range vertex ∧ arc j 1 ∈ range vertex
  fibers : ∀ (i j : J) (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
    arc i s = arc j t → i = j ∧ s = t
  avoids : ∀ j (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → arc j t ∉ range vertex
  cover : range vertex ∪ ⋃ j, range (arc j) = carrier

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)

abbrev Space : Type := d.carrier

def vertex (k : V) : (Space d) := ⟨d.vertex k, by
  rw [← d.cover]
  exact Or.inl (mem_range_self k)⟩

def arc (j : J) (t : I) : (Space d) := ⟨d.arc j t, by
  rw [← d.cover]
  exact Or.inr (mem_iUnion.mpr ⟨j, mem_range_self t⟩)⟩

lemma vertex_injective : Function.Injective d.vertex := d.vertex_injective

lemma space_vertex_injective : Function.Injective (vertex d) := by
  intro x y h
  exact d.vertex_injective (congrArg Subtype.val h)

lemma continuous_arc (j : J) : Continuous (arc d j) :=
  (d.arc_continuous j).subtype_mk _

def start (j : J) : V := (d.endpoints j).1.choose
def finish (j : J) : V := (d.endpoints j).2.choose

@[simp] lemma start_value (j : J) : vertex d (start d j) = arc d j 0 :=
  Subtype.ext (d.endpoints j).1.choose_spec
@[simp] lemma finish_value (j : J) : vertex d (finish d j) = arc d j 1 :=
  Subtype.ext (d.endpoints j).2.choose_spec

abbrev Parameters := V ⊕ (J × I)

def parameterMap : Parameters (V := V) (J := J) → (Space d) :=
  Sum.elim (vertex d) (fun p => arc d p.1 p.2)

@[simp] lemma parameterMap_vertex (k : V) : parameterMap d (.inl k) = vertex d k := rfl
@[simp] lemma parameterMap_arc (j : J) (t : I) :
    parameterMap d (.inr (j, t)) = arc d j t := rfl

lemma parameterMap_surjective : Function.Surjective (parameterMap d) := by
  intro x
  have hx : x.val ∈ range d.vertex ∪ ⋃ j, range (d.arc j) := by
    rw [d.cover]
    exact x.property
  rcases hx with ⟨k, hk⟩ | hx
  · exact ⟨.inl k, Subtype.ext hk⟩
  · obtain ⟨j, t, ht⟩ := mem_iUnion.mp hx
    exact ⟨.inr (j, t), Subtype.ext ht⟩

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]

omit [TopologicalSpace J] [DiscreteTopology J] in
lemma continuous_vertex : Continuous (vertex d) := continuous_of_discreteTopology

lemma continuous_parameterMap : Continuous (parameterMap d) := by
  apply continuous_sumElim.mpr
  refine ⟨continuous_vertex d, ?_⟩
  exact continuous_prod_of_discrete_left.mpr (continuous_arc d)

variable [Finite V] [Finite J] [T2Space X]

lemma parameterMap_proper : IsProperMap (parameterMap d) :=
  (continuous_parameterMap d).isProperMap

lemma parameterMap_quotient : IsQuotientMap (parameterMap d) :=
  (parameterMap_proper d).isClosedMap.isQuotientMap
    (continuous_parameterMap d) (parameterMap_surjective d)

def vertexSet : Set (Space d) := range (vertex d)
def midpoint (j : J) : (Space d) := arc d j ⟨1 / 2, by norm_num, by norm_num⟩
def midpointSet : Set (Space d) := range (midpoint d)
def stars : Set (Space d) := (midpointSet d)ᶜ
def edges : Set (Space d) := (vertexSet d)ᶜ

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite J] in
lemma vertexSet_closed : IsClosed (vertexSet d) := Set.finite_range _ |>.isClosed
omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] in
lemma midpointSet_closed : IsClosed (midpointSet d) := Set.finite_range _ |>.isClosed
omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] in
lemma stars_open : IsOpen (stars d) := (midpointSet_closed d).isOpen_compl
omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite J] in
lemma edges_open : IsOpen (edges d) := (vertexSet_closed d).isOpen_compl

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma arc_mem_vertexSet_iff (j : J) (t : I) :
    arc d j t ∈ vertexSet d ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hn
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (by
      intro he
      exact hn (Or.inl (Subtype.ext he.symm)))
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (by
      intro he
      exact hn (Or.inr (Subtype.ext he)))
    obtain ⟨k, hk⟩ := h
    exact d.avoids j t h0 h1 ⟨k, congrArg Subtype.val hk⟩
  · rintro (rfl | rfl)
    · exact ⟨start d j, start_value d j⟩
    · exact ⟨finish d j, finish_value d j⟩

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma arc_mem_edges_iff (j : J) (t : I) :
    arc d j t ∈ edges d ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [edges, mem_compl_iff, arc_mem_vertexSet_iff]
  constructor
  · intro h
    constructor
    · exact lt_of_le_of_ne t.property.1 (by
        intro he
        exact h (Or.inl (Subtype.ext he.symm)))
    · exact lt_of_le_of_ne t.property.2 (by
        intro he
        exact h (Or.inr (Subtype.ext he)))
  · rintro ⟨h0, h1⟩ (rfl | rfl) <;> norm_num at *

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma vertex_not_midpoint (k : V) : vertex d k ∉ midpointSet d := by
  rintro ⟨j, he⟩
  exact d.avoids j _ (by norm_num) (by norm_num) ⟨k, congrArg Subtype.val he.symm⟩

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma arc_mem_stars_iff (j : J) (t : I) :
    arc d j t ∈ stars d ↔ (t : ℝ) ≠ 1 / 2 := by
  constructor
  · intro ht he
    apply ht
    refine ⟨j, ?_⟩
    exact congrArg (arc d j) (Subtype.ext he).symm
  · intro ht hm
    obtain ⟨k, hk⟩ := hm
    have hh := d.fibers j k t ⟨1 / 2, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (congrArg Subtype.val hk.symm)
    exact ht (congrArg Subtype.val hh.2)

omit [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace J] [DiscreteTopology J] in
lemma cover : ∀ x : (Space d), x ∈ interior (stars d) ∨ x ∈ interior (edges d) := by
  intro x
  rw [(stars_open d).interior_eq, (edges_open d).interior_eq]
  by_cases h : x ∈ vertexSet d
  · obtain ⟨k, rfl⟩ := h
    exact Or.inl (vertex_not_midpoint d k)
  · exact Or.inr h

/-- True descent along a quotient map; its fiber equality is a proof, not a new graph input. -/
def descend {A B T : Type} (q : A → B) (hq : Function.Surjective q)
    (f : A → T) (_hf : ∀ a b, q a = q b → f a = f b) : B → T :=
  fun b => f (hq b).choose

lemma descend_comp {A B T : Type} (q : A → B) (hq : Function.Surjective q)
    (f : A → T) (hf : ∀ a b, q a = q b → f a = f b) (a : A) :
    descend q hq f hf (q a) = f a := hf _ _ (hq (q a)).choose_spec

lemma continuous_descend {A B T : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace T] (q : A → B) (hq : IsQuotientMap q)
    (f : A → T) (hf : ∀ a b, q a = q b → f a = f b) (hc : Continuous f) :
    Continuous (descend q hq.surjective f hf) := by
  apply hq.continuous_iff.mpr
  exact hc.congr (fun a => (descend_comp q hq.surjective f hf a).symm)

/-- A subtype of a topological sum, with the genuine induced topologies. -/
def subtypeSumHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p : A ⊕ B → Prop) : {x // p x} ≃ₜ ({a // p (.inl a)} ⊕ {b // p (.inr b)}) := by
  let e : ({a // p (.inl a)} ⊕ {b // p (.inr b)}) ≃ {x // p x} :=
    Equiv.subtypeSum.symm
  have he : (e : _ → _) = Sum.elim
      (fun a : {a // p (.inl a)} => (⟨.inl a.val, a.property⟩ : {x // p x}))
      (fun b : {b // p (.inr b)} => (⟨.inr b.val, b.property⟩ : {x // p x})) := by
    funext x
    cases x <;> rfl
  have hc : Continuous e := by
    rw [he]
    exact continuous_sumElim.mpr
      ⟨(continuous_inl.comp continuous_subtype_val).subtype_mk _,
        (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
  have ho : IsOpenMap e := by
    rw [he]
    exact (isOpenMap_inl.restrictPreimage {x | p x}).sumElim
      (isOpenMap_inr.restrictPreimage {x | p x})
  exact (e.toHomeomorphOfContinuousOpen hc ho).symm

def allSubtypeHomeomorph {A : Type} [TopologicalSpace A] (p : A → Prop) (hp : ∀ a, p a) :
    {a // p a} ≃ₜ A where
  toFun := Subtype.val
  invFun a := ⟨a, hp a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

def productSubtypeRight {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p : B → Prop) : {x : A × B // p x.2} ≃ₜ A × {b // p b} where
  toFun x := (x.val.1, ⟨x.val.2, x.property⟩)
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev CutInterval := {t : I // (t : ℝ) ≠ 1 / 2}
abbrev CutParameters := V ⊕ (J × CutInterval)

def starParameterHomeomorph :
    ((parameterMap d) ⁻¹' stars d) ≃ₜ CutParameters (V := V) (J := J) :=
  (subtypeSumHomeomorph (fun x => parameterMap d x ∈ stars d)).trans
    (Homeomorph.sumCongr
      (allSubtypeHomeomorph _ (vertex_not_midpoint d))
      (((Homeomorph.refl (J × I)).subtype
        (fun p => arc_mem_stars_iff d p.1 p.2)).trans (productSubtypeRight _)))

def starParameterMap : CutParameters (V := V) (J := J) → stars d :=
  ((stars d).restrictPreimage (parameterMap d)) ∘ (starParameterHomeomorph d).symm

lemma starParameterMap_proper : IsProperMap (starParameterMap d) :=
  ((parameterMap_proper d).restrictPreimage (stars d)).comp
    (starParameterHomeomorph d).symm.isProperMap

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma starParameterMap_surjective : Function.Surjective (starParameterMap d) :=
  ((parameterMap_surjective d).restrictPreimage _).comp
    (starParameterHomeomorph d).symm.surjective

lemma starParameterMap_quotient : IsQuotientMap (starParameterMap d) :=
  (starParameterMap_proper d).isClosedMap.isQuotientMap
    (starParameterMap_proper d).continuous (starParameterMap_surjective d)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starParameterMap_vertex (k : V) :
    (starParameterMap d (.inl k)).val = vertex d k := rfl
omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starParameterMap_arc (j : J) (t : CutInterval) :
    (starParameterMap d (.inr (j, t))).val = arc d j t.val := rfl

def strictIntervalHomeomorph :
    {t : I // 0 < (t : ℝ) ∧ (t : ℝ) < 1} ≃ₜ Ioo (0 : ℝ) 1 where
  toFun t := ⟨t.val.val, t.property⟩
  invFun t := ⟨⟨t.val, t.property.1.le, t.property.2.le⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def edgeParameterHomeomorph :
    ((parameterMap d) ⁻¹' edges d) ≃ₜ J × Ioo (0 : ℝ) 1 := by
  have hr : ((parameterMap d) ⁻¹' edges d) ⊆ range (@Sum.inr V (J × I)) := by
    rintro (k | p) hp
    · exact (hp ⟨k, rfl⟩).elim
    · exact mem_range_self p
  exact (IsEmbedding.inr.homeomorphOfSubsetRange hr).symm.trans
    (((Homeomorph.refl (J × I)).subtype
      (fun p => arc_mem_edges_iff d p.1 p.2)).trans
        ((productSubtypeRight _).trans
          (Homeomorph.prodCongr (Homeomorph.refl J) strictIntervalHomeomorph)))

def edgeParameterMap : (J × Ioo (0 : ℝ) 1) → edges d :=
  ((edges d).restrictPreimage (parameterMap d)) ∘ (edgeParameterHomeomorph d).symm

lemma edgeParameterMap_quotient : IsQuotientMap (edgeParameterMap d) :=
  ((parameterMap_quotient d).restrictPreimage_isOpen (edges_open d)).comp
    (edgeParameterHomeomorph d).symm.isQuotientMap

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma edgeParameterMap_value (p : J × Ioo (0 : ℝ) 1) :
    (edgeParameterMap d p).val = arc d p.1
      ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩ := rfl

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma edgeParameterMap_injective : Function.Injective (edgeParameterMap d) := by
  rintro ⟨j, s⟩ ⟨k, t⟩ he
  have he' : (edgeParameterMap d (j, s)).val = (edgeParameterMap d (k, t)).val :=
    congrArg Subtype.val he
  rw [edgeParameterMap_value, edgeParameterMap_value] at he'
  have h := d.fibers j k
    ⟨s.val, s.property.1.le, s.property.2.le⟩
    ⟨t.val, t.property.1.le, t.property.2.le⟩ t.property.1 t.property.2
      (congrArg Subtype.val he')
  have hst : s.val = t.val := congrArg (fun u : I => u.val) h.2
  exact Prod.ext h.1 (Subtype.ext hst)

/-- The actual open native edges, not a separately supplied graph realization. -/
def openEdgesHomeomorph : (J × Ioo (0 : ℝ) 1) ≃ₜ edges d :=
  (Equiv.ofBijective (edgeParameterMap d)
    ⟨edgeParameterMap_injective d, (edgeParameterMap_quotient d).surjective⟩).toHomeomorph
      (fun _s => (edgeParameterMap_quotient d).isOpen_preimage)

@[simp] lemma openEdgesHomeomorph_value (p : J × Ioo (0 : ℝ) 1) :
    (openEdgesHomeomorph d p).val = arc d p.1
      ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩ := rfl

end WP.Topology.RationalNativeGraph
