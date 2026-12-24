import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeSpineCollar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel WP.V5.Stage1.SupportRelativeCandidate
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual recorded collar of every frontier cycle pushes that circle
into any prescribed open neighborhood of the spine, without touching the
spine. The original circle retains its free class and actual cycle label. -/
theorem moving_edge_frontier_loops_push_into_spine_neighborhood
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hC : NeighborhoodSpineCollars D)
    (V : Set (OrbitSurface Γ)) (hV : IsOpen V) (hN : N.support ⊆ V)
    (j : D.rotation.BoundaryCycle N) :
    ∃ f : ClosedLoop (OrbitSurface Γ),
      (NeighborhoodData.frontierLoop N D
        (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics j)).FreelyHomotopic f ∧
      f.trace ⊆ V \ N.support := by
  obtain ⟨E,hE⟩ := hC
  let K := D.region ∩ Vᶜ
  have hK : IsCompact K := D.compact.inter_right hV.isClosed_compl
  let r : K → ℝ := fun x =>
    (E.symm ⟨⟨x.val,x.property.1⟩,fun hx => x.property.2 (hN hx)⟩).2.val
  have hr : Continuous r := by
    apply continuous_subtype_val.comp
    apply continuous_snd.comp
    apply E.symm.continuous.comp
    exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨b,hb⟩ := (isCompact_range hr).bddAbove
  let L : Ici (0:ℝ) := ⟨max b 0+1,by
    have h := le_max_right b 0
    change 0 ≤ max b 0+1
    linarith⟩
  have hL (q : BoundaryWalkSpace N D.rotation) : (E (q,L)).val.val ∈ V := by
    by_contra h
    let x : K := ⟨(E (q,L)).val.val,(E (q,L)).val.property,h⟩
    have hx : r x = L.val := by
      change (E.symm (E (q,L))).2.val = L.val
      rw [E.symm_apply_apply]
    have hle := hb (mem_range_self (f := r) x)
    rw [hx] at hle
    have h' := le_max_left b 0
    change max b 0 + 1 ≤ b at hle
    linarith
  let c := cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics j
  let P : C((BoundaryWalkSpace N D.rotation) × Ici (0:ℝ),OrbitSurface Γ) :=
    ⟨fun x => (E x).val.val, continuous_subtype_val.comp (continuous_subtype_val.comp E.continuous)⟩
  let f : ClosedLoop (OrbitSurface Γ) :=
    ⟨⟨fun t => P (c.map t,L),P.continuous.comp (c.map.continuous.prodMk continuous_const)⟩,
      congrArg (fun q => P (q,L)) c.closed⟩
  let s (t : unitInterval) : Ici (0:ℝ) := ⟨t.val*L.val,mul_nonneg t.property.1 L.property⟩
  have hs : Continuous s := (continuous_subtype_val.mul continuous_const).subtype_mk _
  refine ⟨f,⟨{
      toFun := fun p => P (c.map p.2,s p.1),
      continuous_toFun := P.continuous.comp ((c.map.continuous.comp continuous_snd).prodMk
        (hs.comp continuous_fst)),
      map_zero_left := ?_,
      map_one_left := ?_,
      prop' := ?_ }⟩,?_⟩
  · intro t
    have h₀ : s 0 = ⟨0,by simp⟩ := Subtype.ext (by simp [s])
    change (E (c.map t,s 0)).val.val = (D.boundaryHomeo (c.map t)).val.val
    rw [h₀,hE]
  · intro t
    have h₁ : s 1 = L := Subtype.ext (by simp [s])
    change P (c.map t,s 1) = P (c.map t,L)
    rw [h₁]
  · intro t
    change P (c.map 0,s t) = P (c.map 1,s t)
    rw [c.closed]
  · rintro _ ⟨t,rfl⟩
    exact ⟨hL (c.map t),(E (c.map t,L)).property⟩

end WP.V5.Stage1.LeafNeighborhood
