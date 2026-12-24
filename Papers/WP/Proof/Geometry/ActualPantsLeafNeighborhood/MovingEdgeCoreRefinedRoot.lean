import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Group

/-! The convex core recovers the exact augmented physical root once its
frontier is supported on the actual augmented cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))

/-- There is no area lost between the physical core and the refined root
if every point of the former's true frontier belongs to the augmented
cut. The core is compared in the given lift of the original root. -/
theorem actual_refined_root_eq_core_of_frontier
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (C : Set ℍ) (hC : IsClosed C)
    (hConv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (hSub : C ⊆ pieceDomain Γ F z) (hFront : frontier C ⊆ upstairsCut Γ F) :
    cutComponent Γ F z = interior C ∧ pieceDomain Γ F z = C := by
  have hInt : interior C ⊆ cutComponent Γ F z := by
    rw [← pieceDomain_interior_eq_component Γ F z hz]
    exact interior_mono hSub
  have hCover : cutComponent Γ F z ⊆ interior C ∪ Cᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · left
      apply (mem_interior_iff_notMem_frontier hxC).mpr
      intro hxF
      exact cutComponent_subset Γ F z hx (hFront hxF)
    · exact Or.inr hxC
  have hDis : Disjoint (interior C) Cᶜ :=
    Set.disjoint_left.mpr (fun _ hx hn => hn (interior_subset hx))
  have hPre : IsPreconnected (cutComponent Γ F z) := isPreconnected_connectedComponentIn
  have hLeft := hPre.subset_left_of_subset_union isOpen_interior hC.isOpen_compl hDis hCover
    ⟨o,hInt ho,ho⟩
  have he := Subset.antisymm hLeft hInt
  refine ⟨he,?_⟩
  change closure (cutComponent Γ F z) = C
  rw [he]
  exact CoreDoubleSeam.closure_interior_domain C hC hConv o ho

end WP.V5.Stage1.LeafNeighborhood
