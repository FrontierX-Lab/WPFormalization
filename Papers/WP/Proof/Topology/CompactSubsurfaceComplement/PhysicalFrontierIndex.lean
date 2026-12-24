import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Papers.WP.Proof.Geometry.ActualConvexBoundaryComponents

/-! An original physical line projects to the complete original finite
boundary label, retaining that exact attaching trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.SubsurfaceCandidate
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial

/-- The literal indexed circles are the genuine connected components
of the given complete frontier homeomorphism. -/
theorem range_boundary_label_eq_connectedComponent {X : Type} [TopologicalSpace X]
    {b : ℕ} (e : (Fin b × LoopCircle) ≃ₜ X) (i : Fin b) (t : LoopCircle) :
    range (fun s => e (i,s)) = connectedComponent (e (i,t)) := by
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
  let G : Set (Fin b × LoopCircle) := (Prod.fst : Fin b × LoopCircle → Fin b) ⁻¹' {i}
  have hGOpen : IsOpen G := (isOpen_discrete {i}).preimage continuous_fst
  have hGClosed : IsClosed G := isClosed_singleton.preimage continuous_fst
  have hRange : e '' G = range (fun s => e (i,s)) := by
    ext p
    constructor
    · rintro ⟨⟨j,s⟩,hj,rfl⟩
      have he : j = i := hj
      exact ⟨s,he.symm ▸ rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨(i,s),rfl,rfl⟩
  have hClopen : IsClopen (range (fun s => e (i,s))) := hRange ▸
    ⟨e.isClosedMap _ hGClosed,e.isOpenMap _ hGOpen⟩
  have hHit : e (i,t) ∈ range (fun s => e (i,s)) := mem_range_self t
  have hPre : IsPreconnected (range (fun s => e (i,s))) :=
    isPreconnected_range (e.continuous.comp (continuous_const.prodMk continuous_id))
  exact (hPre.subset_connectedComponent hHit).antisymm (hClopen.connectedComponent_subset hHit)

/-- Any genuine physical boundary axis projects to exactly one indexed
physical boundary of the original convex quotient. -/
theorem actual_physical_axis_projects_to_indexed_circle (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hGeo : LocallyGeodesicBoundary C)
    {b : ℕ} (e : (Fin b × LoopCircle) ≃ₜ physicalBoundary Γ C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ j : Fin b, OrbitSurface.projection Γ '' range (conjugateAxis P) =
      (Subtype.val : Space Γ C → OrbitSurface Γ) '' indexedCircle e j := by
  let z := boundaryProjection Γ C hInv hClosed (boundaryLineParam C P hP 0)
  have hz : z ∈ boundaryLineTrace Γ C hInv hClosed P :=
    ⟨boundaryLineParam C P hP 0,mem_range_self 0,rfl⟩
  obtain ⟨⟨i,t⟩,ht⟩ := e.surjective z
  have hComp := boundaryLineTrace_eq_component Γ C hInv hClosed hGeo P hP z hz
  have hTrace : boundaryLineTrace Γ C hInv hClosed P = range (fun s => e (i,s)) :=
    hComp.trans (ht ▸ (range_boundary_label_eq_connectedComponent e i t)).symm
  refine ⟨i,?_⟩
  ext a
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    let z' := boundaryProjection Γ C hInv hClosed (boundaryLineParam C P hP s)
    have hz' : z' ∈ boundaryLineTrace Γ C hInv hClosed P :=
      ⟨boundaryLineParam C P hP s,mem_range_self s,rfl⟩
    obtain ⟨u,hu⟩ := hTrace ▸ hz'
    exact ⟨(e (i,u)).val,⟨u,rfl⟩,congrArg (fun w : physicalBoundary Γ C => w.val.val) hu⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    have hs : e (i,s) ∈ boundaryLineTrace Γ C hInv hClosed P := hTrace.symm ▸ mem_range_self s
    obtain ⟨t,ht⟩ := (boundaryLineTrace_mem_iff Γ C hInv hClosed P hP _).mp hs
    exact ⟨conjugateAxis P t,mem_range_self t,ht⟩

end WP.V5.Stage1.SupportRelativeCandidate
