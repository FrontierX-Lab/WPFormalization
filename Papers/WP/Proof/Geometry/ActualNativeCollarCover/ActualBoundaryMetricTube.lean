import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryTraceIdentity

/-! The original translated Fermi radial distance and its metric tube descend
to the SAME actual child quotient. Equal whole boundary traces therefore give
equal full tubes, with the radius unchanged. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open Axial Axial.Classification WP.Geometry.HyperbolicCollar

theorem actual_lift_distance_Fermi (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (x : ℍ) :
    infDist x (axisLift Gamma c delta) = |(actualCutLiftFermiChart Gamma c delta x).1| := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hdist : infDist x (axisLift Gamma c delta) =
      infDist ((delta : SL(2, ℝ))⁻¹ • x) (range u.axis) := by
    simpa only [axisLift, Subgroup.smul_def, smul_inv_smul] using
      (infDist_image (isometry_smul ℍ (delta : SL(2, ℝ)))
        (x := (delta : SL(2, ℝ))⁻¹ • x) (t := range u.axis))
  rw [hdist, representedAxis_range_eq Gamma u gamma hgamma hdeck,
    actual_upstairs_distance_Fermi]
  rfl

theorem actual_child_lift_tube_image (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (delta : Gamma) (R : ℝ) :
    OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma c delta).symm '' {p : Plane | |p.1| < R}) =
      {q | infDist q (OrbitSurface.projection (pieceGroup Gamma F z) ''
        axisLift Gamma c delta) < R} := by
  have hS : (axisLift Gamma c delta).Nonempty :=
    ⟨(delta : SL(2, ℝ)) • (Classes.representative Gamma c).axis 0,
      ⟨_, mem_range_self 0, rfl⟩⟩
  rw [← projection_image_metric_tube (pieceGroup Gamma F z) _ hS R]
  congr 1
  ext x
  change x ∈ (actualCutLiftFermiChart Gamma c delta).symm '' {p : Plane | |p.1| < R} ↔
    infDist x (axisLift Gamma c delta) < R
  rw [actual_lift_distance_Fermi]
  constructor
  · rintro ⟨p, hp, rfl⟩
    change |p.1| < R at hp
    simpa only [Homeomorph.apply_symm_apply] using hp
  · intro hx
    exact ⟨actualCutLiftFermiChart Gamma c delta x, hx,
      (actualCutLiftFermiChart Gamma c delta).symm_apply_apply x⟩

theorem actual_boundary_lift_tube_eq_chosen (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (i : BoundaryCutLift Gamma F z) (R : ℝ) :
    let k := boundaryCutLiftComponent Gamma F z i
    let j := boundaryComponentLift Gamma F hs hd z hz k
    OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm '' {p : Plane | |p.1| < R}) =
      OrbitSurface.projection (pieceGroup Gamma F z) ''
        ((actualCutLiftFermiChart Gamma j.val.1.val j.val.2).symm ''
          {p : Plane | |p.1| < R}) := by
  let j := boundaryComponentLift Gamma F hs hd z hz (boundaryCutLiftComponent Gamma F z i)
  change OrbitSurface.projection (pieceGroup Gamma F z) ''
    ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm '' {p : Plane | |p.1| < R}) =
    OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma j.val.1.val j.val.2).symm '' {p : Plane | |p.1| < R})
  rw [actual_child_lift_tube_image Gamma F z i.val.1.val i.val.2 R,
    actual_child_lift_tube_image Gamma F z j.val.1.val j.val.2 R,
    actual_boundary_lift_trace_eq_chosen Gamma F hs hd z hz i]

end WP.V5.Stage1.FermiCollar
