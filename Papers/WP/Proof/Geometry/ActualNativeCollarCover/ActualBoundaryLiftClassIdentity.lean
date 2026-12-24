import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryTraceIdentity

/-! The actual physical component identifies the SAME original cut class.
This follows from equality of entire projected boundary traces and the original
pairwise-disjoint cut curves, rather than a chosen label or period field. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_boundary_lift_class_eq_chosen (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (i : BoundaryCutLift Gamma F z) :
    (boundaryComponentLift Gamma F hs hd z hz (boundaryCutLiftComponent Gamma F z i)).val.1.val =
      i.val.1.val := by
  let K := pieceGroup Gamma F z
  let j := boundaryComponentLift Gamma F hs hd z hz (boundaryCutLiftComponent Gamma F z i)
  let x := (i.val.2 : SL(2, ℝ)) • (Classes.representative Gamma i.val.1.val).axis 0
  have hx : x ∈ axisLift Gamma i.val.1.val i.val.2 := ⟨_, mem_range_self 0, rfl⟩
  have hq : OrbitSurface.projection K x ∈
      OrbitSurface.projection K '' axisLift Gamma j.val.1.val j.val.2 := by
    rw [← actual_boundary_lift_trace_eq_chosen Gamma F hs hd z hz i]
    exact mem_image_of_mem _ hx
  obtain ⟨y, hy, he⟩ := hq
  have hsame : OrbitSurface.projection Gamma y = OrbitSurface.projection Gamma x := by
    have h := congrArg (ambientMap Gamma F z) he
    change ambientMap Gamma F z (OrbitSurface.projection (pieceGroup Gamma F z) y) =
      ambientMap Gamma F z (OrbitSurface.projection (pieceGroup Gamma F z) x) at h
    simpa only [ambientMap_project] using h
  have hci : OrbitSurface.projection Gamma x ∈ Classes.trace Gamma i.val.1.val := by
    rw [← projection_axisLift Gamma i.val.1.val i.val.2]
    exact mem_image_of_mem _ hx
  have hcj : OrbitSurface.projection Gamma x ∈ Classes.trace Gamma j.val.1.val := by
    rw [← hsame, ← projection_axisLift Gamma j.val.1.val j.val.2]
    exact mem_image_of_mem _ hy
  by_contra hne
  exact disjoint_left.mp (hd j.val.1.val j.val.1.property i.val.1.val i.val.1.property hne) hcj hci

end WP.V5.Stage1.FermiCollar
