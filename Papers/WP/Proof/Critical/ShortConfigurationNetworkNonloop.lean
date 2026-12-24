import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW

/-! A connected embedded network with two actual vertices contains an
actual edge joining different vertices. -/

noncomputable section
set_option autoImplicit false
open Set Topology
universe u

namespace WP.Critical.ShortConfiguration
variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,0} X)
  [PreconnectedSpace N.support]

/-- If every edge were a loop, their compact images could be partitioned
at their initial vertices, contradicting the connectedness of the same
network. This preserves the actual edge as a witness. -/
theorem network_has_nonloop_edge_of_two_vertices (hV : N.vertices.card = 2) :
    ∃ e : N.Edge, N.curve e (N.start e) ≠ N.curve e (N.finish e) := by
  classical
  by_contra! hLoop
  obtain ⟨v,w,hvw,hVertices⟩ := Finset.card_eq_two.mp hV
  let C (x : X) : Set X := ⋃ e : {e : N.Edge // N.curve e (N.start e) = x},
    N.curve e '' Icc (N.start e) (N.finish e)
  have hCompact (x : X) : IsCompact (C x) :=
    isCompact_iUnion (fun e => isCompact_Icc.image (N.lipschitz e).continuous)
  have hNsub : N.support ⊆ C v ∪ C w := by
    intro y hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hy
    have h := N.start_vertex e
    rw [hVertices,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · exact Or.inl (mem_iUnion.mpr ⟨⟨e,h⟩,he⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨e,h⟩,he⟩)
  have hPt (e : N.Edge) (s : ℝ) (hs : s ∈ Icc (N.start e) (N.finish e)) :
      N.curve e s = N.curve e (N.start e) ∨ s ∈ Ioo (N.start e) (N.finish e) := by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl (congrArg (N.curve e) h.symm)
    rcases hs.2.eq_or_lt with he | he
    · exact Or.inl ((congrArg (N.curve e) he).trans (hLoop e).symm)
    · exact Or.inr ⟨h,he⟩
  have hDis : Disjoint (C v) (C w) := by
    apply Set.disjoint_left.mpr
    intro y hv hw
    obtain ⟨e,s,hs,he⟩ := mem_iUnion.mp hv
    obtain ⟨f,t,ht,hf⟩ := mem_iUnion.mp hw
    have hne : e.val ≠ f.val := fun h => hvw (e.property.symm.trans
      ((congrArg (fun e : N.Edge => N.curve e (N.start e)) h).trans f.property))
    rcases hPt e s hs with hS | hS <;> rcases hPt f t ht with hT | hT
    · exact hvw ((hS.trans e.property).symm.trans (he.trans (hf.symm.trans (hT.trans f.property))))
    · have hv' : y ∈ N.vertices := (he.symm.trans hS).symm ▸ N.start_vertex e
      exact Set.disjoint_left.mp (N.interior_avoids f) ⟨t,hT,hf⟩ hv'
    · have hw' : y ∈ N.vertices := (hf.symm.trans hT).symm ▸ N.start_vertex f
      exact Set.disjoint_left.mp (N.interior_avoids e) ⟨s,hS,he⟩ hw'
    · exact Set.disjoint_left.mp (N.interiors_disjoint e f hne) ⟨s,hS,he⟩ ⟨t,hT,hf⟩
  have hMem (x : X) (hx : x ∈ N.vertices) : x ∈ C x := by
    obtain ⟨e,he⟩ := N.vertices_covered x hx
    exact mem_iUnion.mpr ⟨⟨e,he⟩,N.start e,⟨le_rfl,(N.interval_pos e).le⟩,he⟩
  have hv : v ∈ N.vertices := hVertices.symm ▸ Finset.mem_insert_self _ _
  have hw : w ∈ N.vertices := hVertices.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let f : N.support → X := Subtype.val
  let U := f ⁻¹' C v
  let V := f ⁻¹' C w
  have hEq : U = Vᶜ := by
    ext x
    exact ⟨fun hx h => Set.disjoint_left.mp hDis hx h,
      fun hx => (hNsub x.property).resolve_right hx⟩
  have hU : IsClopen U := ⟨(hCompact v).isClosed.preimage continuous_subtype_val,
    hEq.symm ▸ ((hCompact w).isClosed.preimage continuous_subtype_val).isOpen_compl⟩
  have hAll : U = univ := hU.eq_univ ⟨⟨v,N.vertex_mem_support v hv⟩,hMem v hv⟩
  have hW : (⟨w,N.vertex_mem_support w hw⟩ : N.support) ∈ U := hAll.symm ▸ mem_univ _
  exact Set.disjoint_left.mp hDis hW (hMem w hw)

end WP.Critical.ShortConfiguration
