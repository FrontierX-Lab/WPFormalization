import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.WeakRelativeExteriorModels
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PhysicalAnnulusFreeHomotopy
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.OneSide

/-! The exact relative trichotomy yields both older fields: the ordinary
component representations and the original injective physical-boundary
matching with actual unoriented free homotopies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.SubsurfaceCandidate
open WP.V5.Stage1.CollarInjectivity WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

private theorem boundary_circle_map_apply {X : Type} [TopologicalSpace X]
    {b : ℕ} {B : Set X} (e : (Fin b × LoopCircle) ≃ₜ B) (i : Fin b) (s : LoopCircle) :
    (boundaryCircleLoop e i).circleMap s = (e (i,s)).val := by
  obtain ⟨t,rfl⟩ := Quot.exists_rep s
  rfl

private theorem boundary_circle_map_injective {X : Type} [TopologicalSpace X]
    {b : ℕ} {B : Set X} (e : (Fin b × LoopCircle) ≃ₜ B) (i : Fin b) :
    Injective (boundaryCircleLoop e i).circleMap := by
  intro s t h
  rw [boundary_circle_map_apply,boundary_circle_map_apply] at h
  exact congrArg Prod.snd (e.injective (Subtype.ext h))

private theorem boundary_circle_map_range {X : Type} [TopologicalSpace X]
    {b : ℕ} {B : Set X} (e : (Fin b × LoopCircle) ≃ₜ B) (i : Fin b) :
    range (boundaryCircleLoop e i).circleMap = indexedCircle e i := by
  exact congrArg range (funext (boundary_circle_map_apply e i))

private theorem indexed_circle_injective {X : Type} [TopologicalSpace X]
    {b : ℕ} {B : Set X} (e : (Fin b × LoopCircle) ≃ₜ B) :
    Injective (indexedCircle e) := by
  intro i j h
  let t : LoopCircle := Quot.mk loopCircleEndpoint (0 : I)
  have ht : (e (i,t)).val ∈ indexedCircle e i := mem_range_self t
  have ht' : (e (i,t)).val ∈ indexedCircle e j := h ▸ ht
  obtain ⟨s,hs⟩ := ht'
  exact (congrArg Prod.fst (e.injective (Subtype.ext hs))).symm

set_option maxHeartbeats 2000000 in
/-- The original weak compact-subsurface target is a consequence of the
original exact relative trichotomy, using actual quotient planar charts
and literal original indexed circles. -/
theorem actual_weak_compact_subsurface_of_relative (T : GenericRelativeExteriorTarget) :
    GenericCompactSubsurfaceTarget := by
  intro Γ _ _ hFG hNC C hInv hClosed hConv hInt hGeo hArea hPhysical b eQ U hCompact hU hIn _ k eU x hπ
  have hModels := T Γ hFG hNC C hInv hClosed hConv hInt hGeo hArea hPhysical b eQ
    U hCompact hU hIn k eU x hπ
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨i,hi | ⟨j,hj⟩ | hi⟩ := hModels p hp
    · exact Or.inl (relativeDisk_ordinary_plane hi)
    · exact Or.inr (Or.inr (relativeBoundaryAnnulus_ordinary_halfCylinder hj))
    · exact Or.inr (Or.inl (relativeCusp_ordinary_cylinder hi))
  let t₀ : LoopCircle := Quot.mk loopCircleEndpoint (0 : I)
  let p (j : Fin b) : Space Γ C := (eQ (j,t₀)).val
  let D (j : Fin b) : Set (Space Γ C) := connectedComponentIn Uᶜ (p j)
  have hpPhysical (j : Fin b) : p j ∈ physicalBoundary Γ C := (eQ (j,t₀)).property
  have hp (j : Fin b) : p j ∈ Uᶜ := by
    intro h
    exact (hpPhysical j).2 (hIn h)
  have hpD (j : Fin b) : p j ∈ D j := mem_connectedComponentIn (hp j)
  have hEnd (j : Fin b) : ∃ i : Fin k, RelativeBoundaryAnnulus (D j)
      (indexedCircle eU i) (indexedCircle eQ j) ∧ D j ∩ physicalBoundary Γ C = indexedCircle eQ j := by
    obtain ⟨i,hi | ⟨l,hAnn⟩ | hi⟩ := hModels (p j) (hp j)
    · obtain ⟨E⟩ := relativeDisk_ordinary_plane hi
      exact (disjoint_left.mp (physical_points_avoid_open_charted_region Γ C (D j) E)
        (hpD j) (hpPhysical j)).elim
    · have hl : indexedCircle eQ l ⊆ physicalBoundary Γ C := by
        rintro _ ⟨u,rfl⟩
        exact (eQ (l,u)).property
      have hPhy := relativeAnnulus_physical_intersection Γ C hl hAnn
      have hP : p j ∈ indexedCircle eQ l := hPhy ▸ (show p j ∈ D j ∩ physicalBoundary Γ C from
          ⟨hpD j,hpPhysical j⟩)
      obtain ⟨u,hu⟩ := hP
      have he : l = j := congrArg Prod.fst (eQ.injective (Subtype.ext hu))
      exact ⟨i,he ▸ hAnn,he ▸ hPhy⟩
    · let : ChartedSpace (ℝ × ℝ) (LoopCircle × ℝ) := annulusCharts
      obtain ⟨E⟩ := relativeCusp_ordinary_cylinder hi
      exact (disjoint_left.mp (physical_points_avoid_open_charted_region Γ C (D j) E)
        (hpD j) (hpPhysical j)).elim
  choose J hJ hPhy using hEnd
  have hInjective : Injective J := by
    intro j l hEq
    have hSame : D j = D l := by
      by_contra hn
      have hDis : Disjoint (D j) (D l) := disjoint_left.mpr fun p hpj hpl =>
        hn ((connectedComponentIn_eq hpj).trans (connectedComponentIn_eq hpl).symm)
      have hA : indexedCircle eU (J j) ⊆ frontier U := by rintro _ ⟨s,rfl⟩; exact (eU (J j,s)).property
      have hJ' : RelativeBoundaryAnnulus (D l) (indexedCircle eU (J j)) (indexedCircle eQ l) := hEq.symm ▸ hJ l
      exact core_relative_regions_cannot_share_attachment Γ C hU
        (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _) hA hDis
        (B := indexedCircle eQ) (D := indexedCircle eQ) (Or.inr (Or.inl ⟨j,hJ j⟩))
        (Or.inr (Or.inl ⟨l,hJ'⟩))
    apply indexed_circle_injective eQ
    exact (hPhy j).symm.trans ((congrArg (fun V => V ∩ physicalBoundary Γ C) hSame).trans (hPhy l))
  refine ⟨⟨J,hInjective⟩,?_⟩
  intro j
  exact relativePhysicalAnnulus_boundary_freeHomotopy (D j) (indexedCircle eU (J j))
    (indexedCircle eQ j) (hJ j) (boundaryCircleLoop eQ j) (boundaryCircleLoop eU (J j))
    (boundary_circle_map_injective eQ j) (boundary_circle_map_injective eU (J j))
    (boundary_circle_map_range eQ j) (boundary_circle_map_range eU (J j))

end WP.V5.Stage1.SupportRelativeCandidate
