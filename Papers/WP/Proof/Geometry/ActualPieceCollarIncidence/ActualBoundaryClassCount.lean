import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualMeetingCollarFrontier

/-! Different original cut classes cannot represent the same actual physical
boundary component. Consequently the number of classes incident to a caller
is at most its real physical-boundary count, with the original labels intact. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)

include hs hd hz

theorem actual_boundary_same_component_same_class (i j : BoundaryCutLift Gamma F z)
    (he : boundaryCutLiftComponent Gamma F z i = boundaryCutLiftComponent Gamma F z j) :
    i.val.1.val = j.val.1.val := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let P := liftFrame Gamma j.val.1.val j.val.2
  have hP : range (conjugateAxis P) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact j.property
  have hq : boundaryCutLiftPoint Gamma F z i ∈
      connectedComponent (boundaryCutLiftPoint Gamma F z j) :=
    ConnectedComponents.coe_eq_coe'.mp he
  have htrace := boundaryLineTrace_eq_component K C (pieceDomain_invariant Gamma F z)
    (pieceDomain_closed Gamma F z) (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz)
    P hP (boundaryCutLiftPoint Gamma F z j) (boundaryCutLiftPoint_mem_trace Gamma F z j)
  rw [← htrace] at hq
  obtain ⟨t, ht⟩ := (boundaryLineTrace_mem_iff K C (pieceDomain_invariant Gamma F z)
    (pieceDomain_closed Gamma F z) P hP (boundaryCutLiftPoint Gamma F z i)).mp hq
  have hamb := congrArg (ambientMap Gamma F z) ht
  change ambientMap Gamma F z (OrbitSurface.projection K (conjugateAxis P t)) =
    ambientMap Gamma F z (OrbitSurface.projection K
      (conjugateAxis (liftFrame Gamma i.val.1.val i.val.2) 0)) at hamb
  rw [ambientMap_project, ambientMap_project] at hamb
  have hi : OrbitSurface.projection Gamma
      (conjugateAxis (liftFrame Gamma i.val.1.val i.val.2) 0) ∈
        Classes.trace Gamma i.val.1.val := by
    rw [← projection_axisLift Gamma i.val.1.val i.val.2]
    exact mem_image_of_mem _ ((axisLift_eq_normalized Gamma i.val.1.val i.val.2).symm ▸
      mem_range_self 0)
  have hj : OrbitSurface.projection Gamma (conjugateAxis P t) ∈
      Classes.trace Gamma j.val.1.val := by
    rw [← projection_axisLift Gamma j.val.1.val j.val.2]
    exact mem_image_of_mem _ ((axisLift_eq_normalized Gamma j.val.1.val j.val.2).symm ▸
      mem_range_self t)
  by_contra hn
  exact disjoint_left.mp (hd _ i.val.1.property _ j.val.1.property hn) hi (hamb ▸ hj)

theorem actual_boundary_incident_class_count_le :
    Nat.card {c : F // ∃ delta : Gamma,
      axisLift Gamma c.val delta ⊆ frontier (pieceDomain Gamma F z)} ≤
      Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) := by
  classical
  let I := {c : F // ∃ delta : Gamma,
    axisLift Gamma c.val delta ⊆ frontier (pieceDomain Gamma F z)}
  let liftI (c : I) : BoundaryCutLift Gamma F z :=
    ⟨(c.val, Classical.choose c.property), Classical.choose_spec c.property⟩
  let f (c : I) := boundaryCutLiftComponent Gamma F z (liftI c)
  have hinj : Function.Injective f := by
    intro c d he
    have hclass := actual_boundary_same_component_same_class Gamma F hs hd z hz
      (liftI c) (liftI d) he
    exact Subtype.ext (Subtype.ext hclass)
  let := finite_cut_boundary_components Gamma F hs hd z hz
  exact Nat.card_le_card_of_injective f hinj

end WP.V5.Stage1.FermiCollar
