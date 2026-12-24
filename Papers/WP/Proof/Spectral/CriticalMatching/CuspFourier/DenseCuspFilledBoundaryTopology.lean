import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.TrivialComponent
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CyclicImage
import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus
import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.CompactAnnulusFrontier

/-! The boundary circles of an original non-elementary domain after
compact exterior filling cannot be null or parallel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CollarInjectivity

private theorem preconnected_chooses_closed_side {X : Type*} [TopologicalSpace X]
    {D K : Set X} (hConn : IsPreconnected D) (hK : IsClosed K)
    (hAvoid : Disjoint D (frontier K)) : D ⊆ interior K ∨ D ⊆ Kᶜ := by
  apply hConn.subset_or_subset isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  rw [← hK.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
  exact fun _ hx hfront => Set.disjoint_left.mp hAvoid hx hfront

private theorem filled_domain_exterior_side_of_closed {X : Type*} [TopologicalSpace X]
    {D K : Set X} (hD : IsOpen D) (hConn : IsConnected D) (hK : IsClosed K)
    (hFront : frontier K ⊆ frontier D) (hNotInside : ¬ D ⊆ K) :
    D ⊆ Kᶜ ∧ interior K ⊆ (closure D)ᶜ ∧
      ∀ p ∈ interior K, connectedComponentIn (closure D)ᶜ p ⊆ interior K := by
  have hAvoidD : Disjoint D (frontier K) := Set.disjoint_left.mpr fun p hp hf =>
    (hD.frontier_eq ▸ hFront hf).2 hp
  have hOutside := (preconnected_chooses_closed_side hConn.isPreconnected hK hAvoidD).resolve_left
    (fun h => hNotInside (h.trans interior_subset))
  have hCl : closure Kᶜ = (interior K)ᶜ := closure_compl
  have hInt : interior K ⊆ (closure D)ᶜ :=
    fun p hp hq => (hCl ▸ closure_mono hOutside hq) hp
  refine ⟨hOutside, hInt, fun p hp => ?_⟩
  have hAvoidComp : Disjoint (connectedComponentIn (closure D)ᶜ p) (frontier K) :=
    Set.disjoint_left.mpr fun y hy hf =>
      (connectedComponentIn_subset _ _ hy) (frontier_subset_closure (hFront hf))
  exact (preconnected_chooses_closed_side isPreconnected_connectedComponentIn hK hAvoidComp).resolve_right
    (fun h => h (mem_connectedComponentIn (hInt hp)) (interior_subset hp))

private theorem no_compact_side_after_filling {X : Type*} [TopologicalSpace X]
    [T2Space X] {D K : Set X} (hD : IsOpen D) (hConn : IsConnected D) (hK : IsCompact K)
    (hInt : (interior K).Nonempty) (hFront : frontier K ⊆ frontier D)
    (hNotInside : ¬ D ⊆ K)
    (hFilled : ∀ p ∈ (closure D)ᶜ, ¬ IsCompact (closure (connectedComponentIn (closure D)ᶜ p))) :
    False := by
  obtain ⟨_, hOut, hComp⟩ := filled_domain_exterior_side_of_closed hD hConn hK.isClosed hFront hNotInside
  obtain ⟨p, hp⟩ := hInt
  have hSub := closure_minimal ((hComp p hp).trans interior_subset) hK.isClosed
  exact hFilled p (hOut hp) (hK.of_isClosed_subset isClosed_closure hSub)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem componentGroup_subset_of_domain_subset {D K : Set Q}
    (h : D ⊆ K) (x : ℍ) (hx : π x ∈ D) :
    componentGroup Γ D x ≤ componentGroup Γ K x := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  let C := connectedComponentIn (π ⁻¹' D) x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have haxC : a • x ∈ C := by
    change (fun p : ℍ => a • p) '' C = C at ha
    rw [← ha]
    exact mem_image_of_mem _ hxC
  have hC : C ⊆ connectedComponentIn (π ⁻¹' K) x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC
      ((connectedComponentIn_subset _ _).trans (preimage_mono h))
  exact Subgroup.mem_map.mpr ⟨a, mem_component_stabilizer_of_point Γ K x a x
    (hC hxC) (hC haxC), rfl⟩

private theorem componentGroup_cyclic_of_closed_cylinder
    {T : Type*} [TopologicalSpace T] [ContractibleSpace T] [LocallyPathConnectedSpace T]
    (K : Set Q) (e : (LoopCircle × T) ≃ₜ K) (x : ℍ) (hx : π x ∈ K) :
    IsCyclic (componentGroup Γ K x) := by
  obtain ⟨g, hg⟩ := connected_stabilizer_eq_zpowers_of_cylinder Γ K e x hx
  change IsCyclic ((MulAction.stabilizer Γ (connectedComponentIn (π ⁻¹' K) x)).map Γ.subtype)
  rw [hg, MonoidHom.map_zpowers]
  infer_instance

/-- A simple original boundary circle of the non-elementary filled domain
has nontrivial based class in the actual ambient quotient. -/
theorem actual_filled_domain_boundary_nonnull
    (D : Set Q) (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hNon : ¬ IsCyclic (componentGroup Γ D x))
    (hFilled : ∀ p ∈ (closure D)ᶜ, ¬ IsCompact (closure (connectedComponentIn (closure D)ᶜ p)))
    (f : ClosedLoop Q) (hf : f.Simple) (hfD : f.trace ⊆ frontier D) :
    basedClass f ≠ 1 := by
  intro hn
  obtain ⟨E⟩ := WP.V5.Local.ConformalWitness.OrdinaryNullJordan.null_simple_disk Γ f hf hn
  let : CompactSpace ClosedDisk := by unfold ClosedDisk; infer_instance
  let : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace ClosedDisk := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let K := range E.map
  let e := E.embedding.toHomeomorph
  let : ContractibleSpace K := e.symm.contractibleSpace
  let : LocallyPathConnectedSpace K := e.locallyPathConnectedSpace
  have hNot : ¬ D ⊆ K := by
    intro h
    have hg := WP.V5.Stage1.PlaneArea.componentGroup_eq_bot_of_contractible Γ K x (h hx)
    have hLe := componentGroup_subset_of_domain_subset Γ h x hx
    apply hNon
    have hbot : componentGroup Γ D x = ⊥ := le_antisymm (hg ▸ hLe) bot_le
    rw [hbot]
    infer_instance
  let q : ClosedDisk := ⟨0, by simp [ClosedDisk]⟩
  have hInt : (interior K).Nonempty := ⟨E.map q,
    interior_maximal (image_subset_range _ _) E.inner_open ⟨q, by simp [q], rfl⟩⟩
  exact no_compact_side_after_filling hD hConn (isCompact_range E.map.continuous)
    hInt (E.frontier_eq.symm ▸ hfD) hNot hFilled

/-- Actual old boundary circles of the filled non-elementary comparison
domain have distinct unoriented classes. Two disjoint parallel circles
would cut off a compact annular component which the fill has removed. -/
theorem actual_filled_domain_boundaries_nonparallel
    (D : Set Q) (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hNon : ¬ IsCyclic (componentGroup Γ D x))
    (hFilled : ∀ p ∈ (closure D)ᶜ, ¬ IsCompact (closure (connectedComponentIn (closure D)ᶜ p)))
    (f g : ClosedLoop Q) (hf : f.Simple) (hg : g.Simple)
    (hfD : f.trace ⊆ frontier D) (hgD : g.trace ⊆ frontier D) (hDis : Disjoint f.trace g.trace) :
    ¬ f.UnorientedFreelyHomotopic g := by
  intro h
  obtain ⟨A⟩ := WP.V5.Local.ConformalWitness.OrdinaryEssentialAnnulus.essential_annulus Γ f g hf hg
    (actual_filled_domain_boundary_nonnull Γ D x hx hD hConn hNon hFilled f hf hfD) h hDis
  let K := range A.map
  have hK : IsCompact K := isCompact_range A.map.continuous
  have hEmbedding : IsEmbedding A.map := (A.map.continuous.isClosedEmbedding A.injective).isEmbedding
  let e : (LoopCircle × unitInterval) ≃ₜ K := hEmbedding.toHomeomorph
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hNot : ¬ D ⊆ K := by
    intro hSub
    let : IsCyclic (componentGroup Γ K x) := componentGroup_cyclic_of_closed_cylinder Γ K e x (hSub hx)
    have hLe := componentGroup_subset_of_domain_subset Γ hSub x hx
    exact hNon (isCyclic_of_injective (Subgroup.inclusion hLe) (Subgroup.inclusion_injective hLe))
  obtain ⟨hInt, hFront⟩ := compact_annulus_frontier Γ f g A
  exact no_compact_side_after_filling hD hConn hK hInt (hFront.trans (union_subset hfD hgD)) hNot hFilled

end WP.V5.Stage1.DenseCuspZero
