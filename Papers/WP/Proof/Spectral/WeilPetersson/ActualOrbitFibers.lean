import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitCells

/-! Geometric incidence under restriction of actual multicurve tuples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource WP.Critical.ShortConfiguration WP.Critical
open scoped ENNReal
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  {W : ClassicalWPSource B} {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T hc)
  (Ends : LabelledCutEndCompatibility W T Cuts)
  {g n r q : ℕ} (hs : WP.Stable g n) (ι : Fin q ↪ Fin r)
  {p : T.Orbit g n r} {o : T.Orbit g n q} {X : G.Moduli g n (fun _ => 0)}
  {f : Fin r → H.Primitive g n X} (hp : T.orbitMem p X f) (ho : T.orbitMem o X (f ∘ ι))

local notation "D" => T.cut p
local notation "E" => T.cut o
local notation "F" => Cuts.cut p X f hp
local notation "Q" => Cuts.cut o X (f ∘ ι) ho
local notation "S" => A.model g n X

local notation "m" => parent Cuts ι hp ho

lemma closed_parent {x : (S).surface.Point} {a : Fin (D).components} {c : Fin (E).components}
    (ha : x ∈ closure (cell Cuts hp a)) (hc' : x ∈ cell Cuts ho c) : m a = c :=
  unique_cell Cuts ho (cell_of_closed_off Cuts ho
    (closure_mono (parent_subset Cuts ι hp ho a) ha) (cell_off Cuts ho c hc')) hc'

lemma parent_surjective : Function.Surjective (m) := by
  intro c
  obtain ⟨x, hx⟩ := cell_exists Cuts ho c
  obtain ⟨a, ha⟩ := cell_closed_cover Cuts hp x
  exact ⟨a, closed_parent Cuts ι hp ho ha hx⟩

include AC in
lemma deleted_same (e : Fin r) (he : e ∉ range ι) :
    m ((D).edgeVertex (e, 0)) = m ((D).edgeVertex (e, 1)) := by
  obtain ⟨x, hx⟩ := primitive_trace_nonempty S (A.primitiveEquiv g n X (f e))
  have h : x ∈ cutComplement A (f ∘ ι) := by
    intro i hi
    exact he ⟨i, seam_unique AC hp (e := ι i) (d := e) hi hx⟩
  obtain ⟨c, hc'⟩ := cell_closed_cover Cuts ho x
  have hparent (j : Fin 2) : m ((D).edgeVertex (e, j)) = c :=
    closed_parent Cuts ι hp ho
      (frontier_subset_closure ((cell_frontier Cuts hp).mpr ⟨e, j, rfl, hx⟩))
      (cell_of_closed_off Cuts ho hc' h)
  exact (hparent 0).trans (hparent 1).symm

include AC in
lemma closed_step {x : (S).surface.Point} {a b : Fin (D).components}
    (ha : x ∈ closure (cell Cuts hp a)) (hb : x ∈ closure (cell Cuts hp b))
    (hc' : x ∈ cutComplement A (f ∘ ι)) :
    a = b ∨ (D).DeletedAdjacent ι a b := by
  by_cases hx : x ∈ cutComplement A f
  · exact Or.inl (unique_cell Cuts hp (cell_of_closed_off Cuts hp ha hx)
      (cell_of_closed_off Cuts hp hb hx))
  have hf {d : Fin (D).components} (hd : x ∈ closure (cell Cuts hp d)) :
      x ∈ frontier (cell Cuts hp d) := by
    rw [closure_eq_self_union_frontier] at hd
    exact hd.resolve_left (fun h => hx (cell_off Cuts hp d h))
  obtain ⟨e, j, hj, he⟩ := (cell_frontier Cuts hp).mp (hf ha)
  obtain ⟨d, k, hk, hd⟩ := (cell_frontier Cuts hp).mp (hf hb)
  have hed := seam_unique AC hp he hd
  subst d
  have hdel : e ∉ range ι := by
    rintro ⟨i, rfl⟩
    exact hc' i he
  subst a b
  fin_cases j <;> fin_cases k
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hdel, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨e, hdel, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl rfl

include AC in
lemma connected_parent (a b : Fin (D).components) (hab : m a = m b) :
    Relation.ReflTransGen ((D).DeletedAdjacent ι) a b := by
  classical
  let U := cell Cuts ho (m a)
  let R := Relation.ReflTransGen ((D).DeletedAdjacent ι) a
  let block (J : Set (Fin (D).components)) := ⋃ d ∈ J, closure (cell Cuts hp d)
  let L : Set (Fin (D).components) := {d | R d}
  have hclosed (J) : IsClosed (block J) :=
    (Set.toFinite J).isClosed_biUnion (fun _ _ => isClosed_closure)
  have hdis {x} (hx : x ∈ U) (hL : x ∈ block L) (hR : x ∈ block Lᶜ) : False := by
    obtain ⟨d, hd, hdx⟩ := mem_iUnion₂.mp hL
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hR
    rcases closed_step AC Cuts ι hp hdx hix (cell_off Cuts ho _ hx) with h | h
    · exact hi (h ▸ hd)
    · exact hi (Relation.ReflTransGen.tail hd h)
  have hcover : U ⊆ (block L)ᶜ ∪ (block Lᶜ)ᶜ := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => hdis hx (by simpa using h)
  by_contra hb
  obtain ⟨x, hx⟩ := cell_exists Cuts hp a
  obtain ⟨y, hy⟩ := cell_exists Cuts hp b
  have hxU : x ∈ U := parent_subset Cuts ι hp ho a hx
  have hyU : y ∈ U := by
    unfold U
    rw [hab]
    exact parent_subset Cuts ι hp ho b hy
  have hconn : IsPreconnected U := ((Q).piece (m a)).image_connected
  obtain ⟨z, _, hzL, hzR⟩ := hconn _ _ (hclosed L).isOpen_compl
    (hclosed Lᶜ).isOpen_compl hcover
    ⟨y, hyU, fun h => hdis hyU h (mem_iUnion₂.mpr ⟨b, hb, subset_closure hy⟩)⟩
    ⟨x, hxU, hdis hxU (mem_iUnion₂.mpr ⟨a, Relation.ReflTransGen.refl, subset_closure hx⟩)⟩
  obtain ⟨d, hd⟩ := cell_closed_cover Cuts hp z
  by_cases h : d ∈ L
  · exact hzL (mem_iUnion₂.mpr ⟨d, h, hd⟩)
  · exact hzR (mem_iUnion₂.mpr ⟨d, h, hd⟩)

end WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
