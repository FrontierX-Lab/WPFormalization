import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitFibers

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

include AC in
private lemma incident_of_closed {x : (S).surface.Point} {a : Fin (D).components}
    {e : Fin r} (ha : x ∈ closure (cell Cuts hp a)) (hx : x ∈ seam A f e) :
    ∃ j, (D).edgeVertex (e, j) = a := by
  rw [closure_eq_self_union_frontier] at ha
  obtain ⟨d, j, hj, hd⟩ := (cell_frontier Cuts hp).mp
    (ha.resolve_left (fun h => cell_off Cuts hp a h e hx))
  have hd' := seam_unique AC hp hd hx
  subst d
  exact ⟨j, hj⟩

include AC in
private lemma retained_to_fine (e : Fin q) (j : Fin 2) :
    ∃ i, (E).edgeVertex (e, j) = m ((D).edgeVertex (ι e, i)) := by
  let c := (E).edgeVertex (e, j)
  let J := {a | m a = c}
  let U := ⋃ a ∈ J, closure (cell Cuts hp a)
  have hU : IsClosed U := (Set.toFinite J).isClosed_biUnion (fun _ _ => isClosed_closure)
  have hsub : cell Cuts ho c ⊆ U := by
    intro x hx
    obtain ⟨a, ha⟩ := cell_closed_cover Cuts hp x
    exact mem_iUnion₂.mpr ⟨a, closed_parent Cuts ι hp ho ha hx, ha⟩
  obtain ⟨x, hx⟩ := primitive_trace_nonempty S (A.primitiveEquiv g n X (f (ι e)))
  have h : x ∈ closure (cell Cuts ho c) :=
    frontier_subset_closure ((cell_frontier Cuts ho).mpr ⟨e, j, rfl, hx⟩)
  obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp (closure_minimal hsub hU h)
  obtain ⟨i, hi⟩ := incident_of_closed AC Cuts hp (e := ι e) hax hx
  rw [← hi] at ha
  exact ⟨i, Eq.symm ha⟩

include AC in
private lemma retained_to_coarse (e : Fin q) (i : Fin 2) :
    ∃ j, (E).edgeVertex (e, j) = m ((D).edgeVertex (ι e, i)) := by
  obtain ⟨x, hx⟩ := primitive_trace_nonempty S (A.primitiveEquiv g n X (f (ι e)))
  have h : x ∈ closure (cell Cuts hp ((D).edgeVertex (ι e, i))) :=
    frontier_subset_closure ((cell_frontier Cuts hp).mpr ⟨ι e, i, rfl, hx⟩)
  exact incident_of_closed AC Cuts ho (e := e)
    (closure_mono (parent_subset Cuts ι hp ho _) h) hx

private lemma flip_pair {α : Type} (u v : Fin 2 → α)
    (h : ∀ j, ∃ i, u j = v i) (h' : ∀ i, ∃ j, u j = v i) :
    ∃ b : Bool, ∀ j, u j = v (if b then j.rev else j) := by
  by_cases he : u 0 = u 1
  · have hv (i : Fin 2) : u 0 = v i := by
      obtain ⟨j, hj⟩ := h' i
      fin_cases j
      · exact hj
      · exact he.trans hj
    refine ⟨false, ?_⟩
    intro j
    fin_cases j
    · exact hv 0
    · exact he.symm.trans (hv 1)
  obtain ⟨i, hi⟩ := h 0
  obtain ⟨j, hj⟩ := h 1
  fin_cases i <;> fin_cases j
  · exact (he (hi.trans hj.symm)).elim
  · refine ⟨false, ?_⟩
    intro k
    fin_cases k
    · exact hi
    · exact hj
  · refine ⟨true, ?_⟩
    intro k
    fin_cases k
    · exact hi
    · exact hj
  · exact (he (hi.trans hj.symm)).elim

include AC in
lemma retained_flip : ∃ flip : Fin q → Bool, ∀ e j,
    (E).edgeVertex (e, j) = m ((D).edgeVertex (ι e, if flip e then j.rev else j)) := by
  have h (e : Fin q) := flip_pair (fun j => (E).edgeVertex (e, j))
    (fun i => m ((D).edgeVertex (ι e, i))) (retained_to_fine AC Cuts ι hp ho e)
    (retained_to_coarse AC Cuts ι hp ho e)
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

include Ends hs in
lemma cusp_parent (j : Fin n) :
    (E).cuspVertex j = m ((D).cuspVertex j) := by
  let C := (W.typeData g n hs).sourceCusps X
  obtain ⟨Y, hY, h₁⟩ := Ends.end_incidence hs p X f hp j
  obtain ⟨Z, _, h₂⟩ := Ends.end_incidence hs o X (f ∘ ι) ho j
  obtain ⟨t, ht⟩ := exists_gt (max Y Z)
  have hy := lt_of_le_of_lt (le_max_left Y Z) ht
  have hz := lt_of_le_of_lt (le_max_right Y Z) ht
  let z : Cusps.Cylinder (C.atlas.height (C.labels j)) :=
    ⟨(0, t), ⟨le_rfl, zero_lt_one⟩, hY.trans_lt hy⟩
  obtain ⟨x, hx, hx'⟩ := h₁ z hy
  obtain ⟨y, hy', hy''⟩ := h₂ z hz
  let := WP.V5.Local.Representation.metricSpaceFromSpecification (B.group g n hs X)
    (B.geometry g n hs X)
  have he := (B.pointIsometry g n hs X).injective (hx'.trans hy''.symm)
  subst y
  exact unique_cell Cuts ho hy' (parent_subset Cuts ι hp ho _ hx)

end WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
