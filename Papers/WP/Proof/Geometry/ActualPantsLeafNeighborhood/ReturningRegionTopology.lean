import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ConnectingRegionTopology
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeOldWaist
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual returning-arc neighborhood is planar. The old waist separates
the original marked pants from the outside collar of the same spine. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Classical

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial FreeLoops
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate WP.V5.Stage1.FirstExteriorArc
open WP.Topology

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
private theorem projected_line_preimage_volume_zero (a : ℝ → ℍ) (ha : Isometry a) :
    volume (OrbitSurface.projection Γ ⁻¹' range (OrbitSurface.projection Γ ∘ a)) = 0 := by
  obtain ⟨P,hP⟩ := exists_frame_range a ha
  have hsub : OrbitSurface.projection Γ ⁻¹' range (OrbitSurface.projection Γ ∘ a) ⊆
      ⋃ d : Γ, range (conjugateAxis ((d : SL(2,ℝ))*P)) := by
    rintro z ⟨t,ht⟩
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ (a t) z).mp ht
    have hAt : a t ∈ range (conjugateAxis P) := by
      rw [←hP]
      exact mem_range_self t
    obtain ⟨u,hu⟩ := hAt
    change (d : SL(2,ℝ)) • a t = z at hd
    rw [←hu] at hd
    exact mem_iUnion.mpr ⟨d,u,by simpa only [conjugateAxis,mul_smul] using hd⟩
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr fun d =>
    volume_conjugateAxis ((d : SL(2,ℝ))*P))

omit [IsCancelSMul Γ ℍ] in
private theorem returning_spine_empty_interior (c : Classes.Primitive Γ)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) :
    interior (Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ) = ∅ := by
  let f := OrbitSurface.projection Γ
  have h₁ : volume (f ⁻¹' Classes.trace Γ c) = 0 := by
    change volume (f ⁻¹' (f '' range (Classes.representative Γ c).axis)) = 0
    rw [←range_comp]
    exact projected_line_preimage_volume_zero Γ _ (Classes.representative Γ c).isometry
  have h₂ : volume (f ⁻¹' ((f ∘ a) '' Icc 0 ℓ)) = 0 :=
    measure_mono_null (preimage_mono (image_subset_range _ _))
      (projected_line_preimage_volume_zero Γ a ha)
  have hn : volume (f ⁻¹' (Classes.trace Γ c ∪ (f ∘ a) '' Icc 0 ℓ)) = 0 := by
    rw [preimage_union,measure_union_null h₁ h₂]
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hOpen : IsOpen (f ⁻¹' interior (Classes.trace Γ c ∪ (f ∘ a) '' Icc 0 ℓ)) :=
    isOpen_interior.preimage (OrbitSurface.continuous_projection Γ)
  exact (ne_of_gt (hOpen.measure_pos volume ⟨z,hp⟩))
    (measure_mono_null (preimage_mono interior_subset) hn)

private theorem returning_two_boundary_cycles
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hC : NeighborhoodSpineCollars D)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hFront : frontier U ⊆ N.support)
    (x y : OrbitSurface Γ) (hx : x ∈ D.region \ N.support) (hy : y ∈ D.region \ N.support)
    (hxU : x ∈ U) (hyU : y ∉ closure U) :
    2 ≤ Nat.card (D.rotation.BoundaryCycle N) := by
  let a : {p : D.region | p.val ∉ N.support} := ⟨⟨x,hx.1⟩,hx.2⟩
  let b : {p : D.region | p.val ∉ N.support} := ⟨⟨y,hy.1⟩,hy.2⟩
  obtain ⟨E,_⟩ := hC
  let c := boundaryWalkCycle N D.rotation (E.symm a).1
  let d := boundaryWalkCycle N D.rotation (E.symm b).1
  have hne : c ≠ d := by
    intro hEq
    let C := WP.Topology.FiniteCyclicInterval.classics
    let A := BoundaryCycleSpace N D.rotation c
    let f : A × Ici (0:ℝ) → OrbitSurface Γ :=
      fun p => ((E (p.1.val,p.2)).val).val
    have hf : Continuous f := by
      have h₁ : Continuous (fun p : A × Ici (0:ℝ) => (p.1.val,p.2)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      exact continuous_subtype_val.comp (continuous_subtype_val.comp (E.continuous.comp h₁))
    let circle := cycleCircleHomeomorph N D.rotation C c
    let e := loopCircleHomeomorphAddCircle.symm.trans circle
    let _ : PreconnectedSpace A := e.surjective.denseRange.preconnectedSpace e.continuous
    let _ : PreconnectedSpace (Ici (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
    have hR : IsPreconnected (range f) := isPreconnected_range hf
    have ha : x ∈ range f := by
      refine ⟨(⟨(E.symm a).1,rfl⟩,(E.symm a).2),?_⟩
      change ((E (E.symm a)).val).val = x
      rw [E.apply_symm_apply]
    have hb : y ∈ range f := by
      refine ⟨(⟨(E.symm b).1,hEq.symm⟩,(E.symm b).2),?_⟩
      change ((E (E.symm b)).val).val = y
      rw [E.apply_symm_apply]
    have hCover : range f ⊆ U ∪ (closure U)ᶜ := by
      rintro _ ⟨p,rfl⟩
      by_cases hp : f p ∈ U
      · exact Or.inl hp
      · refine Or.inr (fun hcl => ?_)
        have hFront' : f p ∈ frontier U := by
          rw [frontier, hU.interior_eq]
          exact ⟨hcl,hp⟩
        exact (E (p.1.val,p.2)).property (hFront hFront')
    have hdis : Disjoint U (closure U)ᶜ := disjoint_left.mpr fun _ hu hcl =>
      hcl (subset_closure hu)
    obtain h | h := hR.subset_or_subset hU isClosed_closure.isOpen_compl hdis hCover
    · exact hyU (subset_closure (h hb))
    · exact h ha (subset_closure hxU)
  let e (i : Fin 2) := if i=0 then c else d
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e,hne,Ne.symm hne] at hij ⊢
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e he

/-- If the geodesic excursion returns to the same old waist from outside
the actual marked pant, the collared regular neighborhood in the source
quotient is a compact topological pair of pants. -/
theorem moving_edge_returning_neighborhood_planar_pair
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (c : Classes.Primitive Γ) (hc : c ∈ F)
    (δ : Γ) (hAxis : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (hFront : frontier (ambientComponentImage Γ F z) = Classes.trace Γ c)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      Classes.trace Γ c ∪ ambientComponentImage Γ F z)
    (V : Set (OrbitSurface Γ)) (hV : IsOpen V)
    (hSub : Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ V) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (old : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ V ∧ NeighborhoodSpineCollars D ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
        (NeighborhoodData.frontierLoop N D
          (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics old)) ∧
      Nonempty (StandardOrientable.PairModel D.region {p | p.val ∈ frontier D.region} 0 3) := by
  obtain ⟨N,D,hN,hDV,hC,hVertices,hEdges,_,_⟩ :=
    moving_edge_returning_arc_collared_neighborhood_with_cells Γ c (hs c hc)
      a ha ℓ hℓ hArc h₀ h₁ (fun t ht h => hAway t ht (Or.inl h)) V hV hSub
  let U := ambientComponentImage Γ F z
  have hU : IsOpen U :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (cutComponent_open Γ F z)
  have hOutside : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ closure U := by
    intro t ht hCl
    have hp := hAway t ht
    have h : OrbitSurface.projection Γ (a t) ∈ frontier U :=
      ⟨hCl,by rw [hU.interior_eq]; exact fun hpU => hp (Or.inr hpU)⟩
    exact hp (Or.inl (hFront ▸ h))
  have hDis : Disjoint U N.support := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hm
    rw [hN] at hm
    have hOld : Disjoint U (Classes.trace Γ c) := by
      rw [← hFront,frontier, hU.interior_eq]
      exact disjoint_sdiff_right
    rcases hm with hm | ⟨t,ht,rfl⟩
    · exact Set.disjoint_left.mp hOld hy hm
    by_cases ht₀ : t = 0
    · subst t
      exact Set.disjoint_left.mp hOld hy h₀
    by_cases ht₁ : t = ℓ
    · subst t
      exact Set.disjoint_left.mp hOld hy h₁
    exact hAway t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩ (Or.inr hy)
  have hOld : Classes.trace Γ c ⊆ interior D.region :=
    (show Classes.trace Γ c ⊆ N.support from hN.symm ▸ subset_union_left).trans D.support_interior
  obtain ⟨f,_,_,_,hTrace⟩ :=
    moving_edge_waist_inward_push_off Γ F hs hd z hz c hc δ hAxis (interior D.region)
      isOpen_interior hOld
  let x := f.map 0
  have hx := hTrace (mem_range_self (f := f.map) 0)
  have hAB : (interior D.region ∩ (closure U)ᶜ).Nonempty := by
    refine ⟨OrbitSurface.projection Γ (a (ℓ/2)), D.support_interior ?_, hOutside _ ?_⟩
    · rw [hN]
      exact Or.inr ⟨ℓ/2,⟨by linarith,by linarith⟩,rfl⟩
    · exact ⟨by linarith,by linarith⟩
  have hABopen : IsOpen (interior D.region ∩ (closure U)ᶜ) :=
    isOpen_interior.inter isClosed_closure.isOpen_compl
  have hNot : ¬ (interior D.region ∩ (closure U)ᶜ ⊆ N.support) := by
    intro h
    rw [← hABopen.interior_eq] at hAB
    have hm := interior_mono h
    rw [hN,returning_spine_empty_interior Γ c a ha ℓ] at hm
    exact Set.not_nonempty_empty (hAB.mono hm)
  obtain ⟨y,hy,hyN⟩ := not_subset.mp hNot
  have hTwo := returning_two_boundary_cycles Γ N D hC U hU (hFront.symm ▸
    (show Classes.trace Γ c ⊆ N.support from hN.symm ▸ subset_union_left))
    x y ⟨interior_subset hx.1,fun hm => Set.disjoint_left.mp hDis hx.2 hm⟩
    ⟨interior_subset hy.1,hyN⟩ hx.2 hy.2
  have hPath : IsPathConnected N.support := by
    rw [hN]
    have hT : IsPathConnected (Classes.trace Γ c) := by
      change IsPathConnected (OrbitSurface.projection Γ '' range (Classes.representative Γ c).axis)
      exact (isPathConnected_range (Classes.representative Γ c).isometry.continuous).image
        (OrbitSurface.continuous_projection Γ)
    have hA : IsPathConnected ((OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ) :=
      ((convex_Icc (0:ℝ) ℓ).isPathConnected ⟨0,le_rfl,hℓ.le⟩).image
        ((OrbitSurface.continuous_projection Γ).comp ha.continuous)
    exact hT.union hA ⟨_,h₀,⟨0,⟨le_rfl,hℓ.le⟩,rfl⟩⟩
  obtain ⟨old,hOldClass⟩ := moving_edge_old_waist_cycle_of_spine Γ F hs hd z hz c hc δ hAxis
    N D hC (hN.symm ▸ subset_union_left) hDis
  exact ⟨N,D,old,hN,hDV,hC,hOldClass,
    moving_edge_neighborhood_pants_of_two_boundary_cycles Γ N D hC hPath
      hVertices (by simpa only [Nat.card_eq_fintype_card] using hEdges) hTwo⟩

end WP.V5.Stage1.LeafNeighborhood
