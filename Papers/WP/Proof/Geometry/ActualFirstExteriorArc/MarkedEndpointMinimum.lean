import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Whole
import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Initial
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FirstExteriorArc

open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut CutNeighborhood
open WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)

/-- The actual lift chamber lies over the specified marked component. -/
def isLiftOfMarkedComponent (i : Fin k) (C : selectedComponents Δ F z) : Prop :=
  ∃ δ : Δ, C.val.val = (fun x : ℍ => δ • x) '' cutComponent Δ F (z i)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem isLiftOfMarkedComponent_translate (i : Fin k) (C : selectedComponents Δ F z)
    (hC : isLiftOfMarkedComponent Δ F z i C) (δ : Δ) :
    isLiftOfMarkedComponent Δ F z i
      ⟨translateComponent Δ F δ C.val, selectedComponents_translate Δ F z C.val C.property δ⟩ := by
  obtain ⟨γ,hγ⟩ := hC
  refine ⟨δ * γ,?_⟩
  simp only [translateComponent_val, hγ, Set.image_image, mul_smul]

/-- A shortest actual arc from a specified marked core to a different
selected lift can be chosen even when other selected lifts have a
smaller mutual distance. The arc misses every selected closed core in
its interior. -/
theorem exists_shortest_frontier_arc_from_marked_component
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hinj : ∀ i, InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (i : Fin k) (C₀ D₀ : selectedComponents Δ F z) (hCD : C₀ ≠ D₀)
    (hC₀ : isLiftOfMarkedComponent Δ F z i C₀)
    (x₀ y₀ : ℍ) (hx₀ : x₀ ∈ componentClosure Δ F C₀.val)
    (hy₀ : y₀ ∈ componentClosure Δ F D₀.val) (B : ℝ) (hB : dist x₀ y₀ < B) :
    ∃ C D : selectedComponents Δ F z, C ≠ D ∧ isLiftOfMarkedComponent Δ F z i C ∧
      ∃ (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ ℓ < B ∧ Isometry a ∧
        a 0 ∈ frontier (componentClosure Δ F C.val) ∧
        a ℓ ∈ frontier (componentClosure Δ F D.val) ∧
        InjOn (OrbitSurface.projection Δ ∘ a) (Icc 0 ℓ) ∧
        (∀ t ∈ Ioo 0 ℓ, ∀ E : selectedComponents Δ F z, a t ∉ componentClosure Δ F E.val) ∧
        ∀ E H : selectedComponents Δ F z, E ≠ H → isLiftOfMarkedComponent Δ F z i E →
          ∀ x ∈ componentClosure Δ F E.val, ∀ y ∈ componentClosure Δ F H.val, ℓ ≤ dist x y := by
  let K := dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)
  have hK : IsCompact K := isCompact_dirichletLift Δ UpperHalfPlane.I _ (cutTrace_compact Δ F)
  let I := {CD ∈ localizedIndexPairs Δ F z K B | isLiftOfMarkedComponent Δ F z i CD.1}
  let A := {p : ℍ × ℍ | p.1 ∈ K ∧ p.2 ∈ cthickening B K ∧
    ∃ C D : selectedComponents Δ F z,
      C ≠ D ∧ isLiftOfMarkedComponent Δ F z i C ∧
      p.1 ∈ componentClosure Δ F C.val ∧ p.2 ∈ componentClosure Δ F D.val}
  have hA : IsCompact A := by
    have he : A = (K ×ˢ cthickening B K) ∩
        ⋃ CD ∈ I, componentClosure Δ F CD.1.val ×ˢ componentClosure Δ F CD.2.val := by
      apply Set.Subset.antisymm
      · rintro p ⟨hx,hy,C,D,hne,hMarked,hC,hD⟩
        refine ⟨⟨hx,hy⟩,mem_iUnion.mpr ⟨(C,D),mem_iUnion.mpr ?_⟩⟩
        exact ⟨⟨⟨hne,⟨p.1,hC,hx⟩,⟨p.2,hD,hy⟩⟩,hMarked⟩,hC,hD⟩
      · intro p hp
        obtain ⟨CD,hCD⟩ := mem_iUnion.mp hp.2
        obtain ⟨hidx,hpoint⟩ := mem_iUnion.mp hCD
        exact ⟨hp.1.1,hp.1.2,CD.1,CD.2,hidx.1.1,hidx.2,hpoint.1,hpoint.2⟩
    rw [he]
    apply (hK.prod hK.cthickening).inter_right
    apply ((localizedIndexPairs_finite Δ F hs hd z K hK B).subset (fun _ h => h.1)).isClosed_biUnion
    intro CD _
    exact (componentClosure_closed Δ F CD.1.val).prod (componentClosure_closed Δ F CD.2.val)
  have translateShort (C D : selectedComponents Δ F z) (hne : C ≠ D)
      (hMarked : isLiftOfMarkedComponent Δ F z i C)
      (x y : ℍ) (hx : x ∈ componentClosure Δ F C.val) (hy : y ∈ componentClosure Δ F D.val)
      (b : ℝ) (hb : b ≤ B) (hxy : dist x y < b) :
      ∃ p ∈ A, dist p.1 p.2 < b := by
    have hDis := selected_component_closures_pairwise_disjoint Δ F z hinj hpair hne
    obtain ⟨a,ℓ,hℓ,hℓb,ha,hStart,hEnd,_⟩ := closed_pair_short_frontier_segment _ _
      (componentClosure_closed Δ F C.val) (componentClosure_closed Δ F D.val) hDis x y hx hy b hxy
    have hlen : dist (a 0) (a ℓ) = ℓ := by
      rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hℓ]
    have hproj : OrbitSurface.projection Δ (a 0) ∈ cutTrace Δ F :=
      componentClosure_frontier_projects_to_cut Δ F C.val _ hStart
    obtain ⟨p,hp,he⟩ := (projection_image_dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)).symm.subset hproj
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ (a 0) p).mp he.symm
    let C' : selectedComponents Δ F z :=
      ⟨translateComponent Δ F δ C.val,selectedComponents_translate Δ F z C.val C.property δ⟩
    let D' : selectedComponents Δ F z :=
      ⟨translateComponent Δ F δ D.val,selectedComponents_translate Δ F z D.val D.property δ⟩
    have hne' : C' ≠ D' := fun he =>
      hne (Subtype.ext (translateComponent_injective Δ F δ (congrArg Subtype.val he)))
    have hC' : p ∈ componentClosure Δ F C'.val := by
      change p ∈ componentClosure Δ F (translateComponent Δ F δ C.val)
      rw [componentClosure_translate]
      exact ⟨a 0,(componentClosure_closed Δ F C.val).frontier_subset hStart,hδ⟩
    have hD' : δ • a ℓ ∈ componentClosure Δ F D'.val := by
      change δ • a ℓ ∈ componentClosure Δ F (translateComponent Δ F δ D.val)
      rw [componentClosure_translate]
      exact ⟨a ℓ,(componentClosure_closed Δ F D.val).frontier_subset hEnd,rfl⟩
    have hdist : dist p (δ • a ℓ) = ℓ := by
      rw [← hδ]
      exact ((isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _).trans hlen
    have htube : δ • a ℓ ∈ cthickening B K := mem_cthickening_of_dist_le _ p B K hp <| by
      rw [dist_comm,hdist]
      exact hℓb.le.trans hb
    exact ⟨(p,δ • a ℓ),⟨hp,htube,C',D',hne',
      isLiftOfMarkedComponent_translate Δ F z i C hMarked δ,hC',hD'⟩,hdist.trans_lt hℓb⟩
  obtain ⟨q,hq,hqB⟩ := translateShort C₀ D₀ hCD hC₀ x₀ y₀ hx₀ hy₀ B le_rfl hB
  obtain ⟨p,hp,hmin⟩ := hA.exists_isMinOn ⟨q,hq⟩ (continuous_fst.dist continuous_snd).continuousOn
  have hpB : dist p.1 p.2 < B := (show dist p.1 p.2 ≤ dist q.1 q.2 from hmin hq).trans_lt hqB
  obtain ⟨hpK,_,C,D,hne,hMarked,hC,hD⟩ := hp
  have hpos : 0 < dist p.1 p.2 := dist_pos.mpr (fun he => Set.disjoint_left.mp
    (selected_component_closures_pairwise_disjoint Δ F z hinj hpair hne) hC (he.symm ▸ hD))
  let ℓ := dist p.1 p.2
  have hDist : ∀ E H : selectedComponents Δ F z, E ≠ H → isLiftOfMarkedComponent Δ F z i E →
      ∀ x ∈ componentClosure Δ F E.val, ∀ y ∈ componentClosure Δ F H.val, ℓ ≤ dist x y := by
    intro E H he hOld x hx y hy
    by_contra h
    obtain ⟨q,hq,hqL⟩ := translateShort E H he hOld x y hx hy ℓ hpB.le (lt_of_not_ge h)
    exact (not_le_of_gt hqL) (hmin hq)
  obtain ⟨a,ha,h₀,h₁⟩ := exists_oriented_isometric_line p.1 p.2 (dist_pos.mp hpos)
  have hStart : a 0 ∈ componentClosure Δ F C.val := h₀.symm ▸ hC
  have hEnd : a ℓ ∈ componentClosure Δ F D.val := h₁.symm ▸ hD
  have hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ E : selectedComponents Δ F z,
      a t ∉ componentClosure Δ F E.val := by
    intro t ht E hE
    by_cases he : E = C
    · subst E
      have hm := hDist C D hne hMarked (a t) hE (a ℓ) hEnd
      rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)] at hm
      linarith [ht.1]
    · have hm := hDist C E (Ne.symm he) hMarked (a 0) hStart (a t) hE
      rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos ht.1] at hm
      exact (not_le_of_gt ht.2) hm
  have hFront : a 0 ∈ frontier (componentClosure Δ F C.val) := by
    rw [h₀]
    exact componentClosure_cut_point_frontier Δ F C.val p.1 hC hpK.2
  have hEndFront : a ℓ ∈ frontier (componentClosure Δ F D.val) :=
    endpoint_frontier_of_internal_avoidance _ a ha.continuous ℓ hpos hEnd (fun t ht => hAvoid t ht D)
  have hProjected := shortest_line_projected_closed_injective_of_translated_start_min Δ F z hs hd
    C D a ha ℓ hpos hFront hEnd (hDist C D hne hMarked)
    (fun δ E hE hne => hDist E D hne (by
      have hE' := isLiftOfMarkedComponent_translate Δ F z i C hMarked δ
      have he : E = ⟨translateComponent Δ F δ C.val,
          selectedComponents_translate Δ F z C.val C.property δ⟩ := Subtype.ext hE
      exact he.symm ▸ hE')) hAvoid
  exact ⟨C,D,hne,hMarked,a,ℓ,hpos,hpB,ha,hFront,hEndFront,hProjected,hAvoid,hDist⟩

/-- A close distinct selected pair on the physical orbit surface supplies
an embedded exterior short arc with the originally marked start label.
A closer third core may become the terminal core. -/
theorem exists_shortest_frontier_arc_from_close_marked_pair
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hz : ∀ i, z i ∈ cutOpen Δ F)
    (hinj : ∀ i, InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (i j : Fin k) (hij : i ≠ j)
    (B : ℝ) (hNear : ∃ x ∈ closure (ambientComponentImage Δ F (z i)),
      ∃ y ∈ closure (ambientComponentImage Δ F (z j)), dist x y < B) :
    ∃ C D : selectedComponents Δ F z, C ≠ D ∧ isLiftOfMarkedComponent Δ F z i C ∧
      ∃ (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ ℓ < B ∧ Isometry a ∧
        a 0 ∈ frontier (componentClosure Δ F C.val) ∧
        a ℓ ∈ frontier (componentClosure Δ F D.val) ∧
        InjOn (OrbitSurface.projection Δ ∘ a) (Icc 0 ℓ) ∧
        (∀ t ∈ Ioo 0 ℓ, ∀ E : selectedComponents Δ F z, a t ∉ componentClosure Δ F E.val) := by
  have hi := RegionCompletion.closure_ambientComponentImage Δ F (z i) (hz i) hs hd
  have hj := RegionCompletion.closure_ambientComponentImage Δ F (z j) (hz j) hs hd
  rw [hi,hj] at hNear
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy⟩ := hNear
  obtain ⟨δ,hδ⟩ := OrbitSurface.exists_dist_projection_eq Δ y x
  let C₀ := originalSelectedComponent Δ F z hz i
  let C : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ C₀.val, selectedComponents_translate Δ F z C₀.val C₀.property δ⟩
  let D := originalSelectedComponent Δ F z hz j
  have hCD : C ≠ D := fun he =>
    transported_original_components_ne Δ F z hz hpair i j hij δ (congrArg Subtype.val he)
  have hMark : isLiftOfMarkedComponent Δ F z i C := ⟨δ,rfl⟩
  have hxC : δ • x ∈ componentClosure Δ F C.val := by
    change δ • x ∈ componentClosure Δ F (translateComponent Δ F δ C₀.val)
    rw [componentClosure_translate, originalSelectedComponent_closure]
    exact ⟨x,hx,rfl⟩
  have hxy' : dist (δ • x) y < B := by
    rw [dist_comm, ← hδ, dist_comm]
    exact hxy
  obtain ⟨C,D,hCD,hMark,a,ℓ,hℓ,hB,ha,h₀,h₁,hInj,hAvoid,_⟩ :=
    exists_shortest_frontier_arc_from_marked_component Δ F z hs hd hinj hpair i
      C D hCD hMark (δ • x) y hxC hy B hxy'
  exact ⟨C,D,hCD,hMark,a,ℓ,hℓ,hB,ha,h₀,h₁,hInj,hAvoid⟩

end WP.V5.Stage1.FirstExteriorArc
