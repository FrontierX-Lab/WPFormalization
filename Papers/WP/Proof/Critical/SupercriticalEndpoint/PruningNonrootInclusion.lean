import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions
import Papers.WP.Proof.Critical.PantsClusterBoundaryCard

/-! Physical comparison of actual cut-component labels when one curve is
added. The old and new labels are attached to the same ambient subsets. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical.ShortConfiguration

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {T : MulticurveTopology.{u, v, w, z} G H}
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {f : Fin r → H.Primitive g n X}
  {γ : H.Primitive g n X} {o : T.Orbit g n r} {p : T.Orbit g n (r + 1)}
  {ho : T.orbitMem o X f} {hp : T.orbitMem p X (Fin.cons γ f)}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

local notation "B" => A.model g n X
local notation "Q" => Cuts.cut o X f ho
local notation "F" => Cuts.cut p X (Fin.cons γ f) hp
local notation "E" => T.cut o
local notation "D" => T.cut p
local notation "extra" => pruningTrace A (Fin.cons γ f) 0

private theorem fine_in_coarse_complement (a : Fin (D).components) :
    pruningPieceInterior F a ⊆ cutComplement A f := by
  intro x hx
  rw [pruningPieceInterior, (F).image_eq] at hx
  intro i
  exact hx.choose i.succ

private theorem fine_interior_nonempty (a : Fin (D).components) :
    (pruningPieceInterior F a).Nonempty := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe ((F).componentEquiv.symm a)
  refine ⟨x.val, ?_⟩
  rw [pruningPieceInterior, (F).image_eq]
  exact ⟨x.property, (congrArg (F).componentEquiv hx).trans ((F).componentEquiv.apply_symm_apply _)⟩

private theorem exists_unique_refinement_parent (a : Fin (D).components) :
    ∃! c : Fin (E).components, pruningPieceInterior F a ⊆ pruningPieceInterior Q c :=
  cut_realization_unique_piece Q _ (fine_interior_nonempty (hp := hp) AC Cuts a)
    ((F).piece a).image_connected (fine_in_coarse_complement (hp := hp) AC Cuts a)

/-- The coarse component containing the actual open refined piece. -/
def pruningRefinementParent (a : Fin (D).components) : Fin (E).components :=
  (exists_unique_refinement_parent (ho := ho) (hp := hp) AC Cuts a).exists.choose

theorem pruningRefinementParent_subset (a : Fin (D).components) :
    pruningPieceInterior F a ⊆ pruningPieceInterior Q (pruningRefinementParent
      (ho := ho) (hp := hp) AC Cuts a) :=
  (exists_unique_refinement_parent (ho := ho) (hp := hp) AC Cuts a).exists.choose_spec

private theorem mem_interior_of_coarse_closure {c : Fin (E).components} {x : (B).surface.Point}
    (hx : x ∈ closure (pruningPieceInterior Q c)) (hc : x ∈ cutComplement A f) :
    x ∈ pruningPieceInterior Q c := by
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨i, _, _, hi⟩ := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mp hx
    exact (hc i hi).elim

/-- If the extra cutting curve lies in a single coarse open piece, both
actual incident refined pieces are contained in that same coarse piece. -/
theorem pruning_extra_edge_physical_parent (c : Fin (E).components)
    (hc : extra ⊆ pruningPieceInterior Q c) (s : Fin 2) :
    pruningRefinementParent (ho := ho) (hp := hp) AC Cuts ((D).edgeVertex (0, s)) = c := by
  obtain ⟨x, hx⟩ := primitive_trace_nonempty B (A.primitiveEquiv g n X γ)
  have hfront : x ∈ frontier (pruningPieceInterior F ((D).edgeVertex (0, s))) :=
    (mem_pruningPiece_frontier (ho := hp) AC Cuts).mpr ⟨0, s, rfl, hx⟩
  have hcl := closure_mono (pruningRefinementParent_subset (ho := ho) (hp := hp) AC Cuts _)
    (frontier_subset_closure hfront)
  have hxc := hc hx
  rw [pruningPieceInterior, (Q).image_eq] at hxc
  have hpar := mem_interior_of_coarse_closure (ho := ho) AC Cuts hcl hxc.choose
  rw [pruningPieceInterior, (Q).image_eq] at hpar
  exact hpar.choose_spec.symm.trans hxc.choose_spec

/-- Every retained cuff still meets a refined piece in each of its former
incident components. Near a point of the cuff the added trace is absent. -/
theorem pruning_retained_edge_physical_parent (i : Fin r) (s : Fin 2) :
    ∃ j : Fin 2, pruningRefinementParent (ho := ho) (hp := hp) AC Cuts
      ((D).edgeVertex (i.succ, j)) = (E).edgeVertex (i, s) := by
  classical
  let c := (E).edgeVertex (i, s)
  let parent := pruningRefinementParent (ho := ho) (hp := hp) AC Cuts
  let U := pruningPieceInterior Q c
  let V : Finset (Fin (D).components) := Finset.univ.filter (fun a => parent a = c)
  obtain ⟨x, hx⟩ := primitive_trace_nonempty B (A.primitiveEquiv g n X (f i))
  have hxF : x ∈ frontier U := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mpr ⟨i, s, rfl, hx⟩
  have hxnot : x ∉ extra := by
    apply Set.disjoint_left.mp ((AC.disjoint_iff g n X _ _
      ((T.orbit_injective p X _ hp).ne (Fin.succ_ne_zero i))).mp
      (T.orbit_disjoint p X _ hp i.succ 0 (Fin.succ_ne_zero i))) hx
  have hOpen : IsOpen (extraᶜ) :=
    (WP.Critical.PantsCluster.primitive_trace_isCompact B _).isClosed.isOpen_compl
  have hxcl : x ∈ closure (U ∩ extraᶜ) := hOpen.closure_inter ⟨frontier_subset_closure hxF, hxnot⟩
  have hsub : U ∩ extraᶜ ⊆ pruningBlock F V := by
    intro y hy
    have hyU := hy.1
    change y ∈ pruningPieceInterior Q c at hyU
    rw [pruningPieceInterior, (Q).image_eq] at hyU
    have hyF : y ∈ cutComplement A (Fin.cons γ f) := by
      intro k
      refine Fin.cases hy.2 (fun j => hyU.choose j) k
    let a := (F).componentEquiv (ConnectedComponents.mk ⟨y, hyF⟩)
    have ha : y ∈ pruningPieceInterior F a := by
      rw [pruningPieceInterior, (F).image_eq]
      exact ⟨hyF, rfl⟩
    have hb := pruningRefinementParent_subset (ho := ho) (hp := hp) AC Cuts a ha
    rw [pruningPieceInterior, (Q).image_eq] at hb
    have hca : parent a = c := hb.choose_spec.symm.trans hyU.choose_spec
    exact mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩, subset_closure ha⟩
  have hblock := closure_minimal hsub (isClosed_pruningBlock F V) hxcl
  obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp hblock
  have hnot : x ∉ pruningPieceInterior F a := by
    intro hh
    exact fine_in_coarse_complement (hp := hp) AC Cuts a hh i hx
  have hfront : x ∈ frontier (pruningPieceInterior F a) := by
    rw [closure_eq_self_union_frontier] at hax
    exact hax.resolve_left hnot
  obtain ⟨k, j, hja, hxk⟩ := (mem_pruningPiece_frontier (ho := hp) AC Cuts).mp hfront
  have hk : k = i.succ := by
    by_contra hne
    have hd := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X _ hp).ne hne)).mp
      (T.orbit_disjoint p X _ hp k i.succ hne)
    exact Set.disjoint_left.mp hd hxk hx
  subst k
  exact ⟨j, hja ▸ (Finset.mem_filter.mp ha).2⟩

end WP.V5.EndpointCuts
