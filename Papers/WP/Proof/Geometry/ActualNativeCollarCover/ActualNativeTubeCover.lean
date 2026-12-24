import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryMetricTube
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryLiftClassIdentity
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNearCutLiftBoundary

/-! Every original caller point in a near-cut metric collar belongs to the
full tube of an ACTUAL physical boundary component, with the SAME original
class and length. The point, actual child quotient and full tube are retained. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial Axial.Classification WP.Geometry.HyperbolicCollar

theorem actual_near_cut_point_in_native_tube (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (b : ℝ) (hb : Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (x : ℍ) (hx : x ∈ pieceDomain Gamma F z)
    (hm : infDist (OrbitSurface.projection Gamma x) (Classes.trace Gamma c) <
      physicalTrimmingRadius (Classes.length Gamma c) b + 1) :
    ∃ k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)),
      finiteCutBoundaryPeriod Gamma F hs hd z hz k = Classes.length Gamma c ∧
      let i := boundaryComponentLift Gamma F hs hd z hz k
      let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
      OrbitSurface.projection (pieceGroup Gamma F z) x ∈
        OrbitSurface.projection (pieceGroup Gamma F z) ''
          ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
            {p : Plane | |p.1| < R + 1}) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  let R := physicalTrimmingRadius (Classes.length Gamma c) b
  change OrbitSurface.projection Gamma x ∈ {p | infDist p
    (OrbitSurface.projection Gamma '' range u.axis) < R + 1} at hm
  rw [← projection_image_metric_tube Gamma (range u.axis) (range_nonempty _) (R + 1)] at hm
  obtain ⟨y, hy, he⟩ := hm
  obtain ⟨delta, hdelt⟩ := (OrbitSurface.projection_eq_iff Gamma y x).mp he
  let e := actualCutLiftFermiChart Gamma c delta
  have hrad : |(e x).1| < R + 1 := by
    have hy' : infDist y (range (hyperbolicAxis gamma hgamma)) < R + 1 := by
      rwa [← representedAxis_range_eq Gamma u gamma hgamma hdeck]
    rw [actual_upstairs_distance_Fermi] at hy'
    rw [← hdelt, actualCutLiftFermiChart_apply]
    change |(axialFermiChart gamma hgamma
      ((delta : SL(2, ℝ))⁻¹ • ((delta : SL(2, ℝ)) • y))).1| < R + 1
    simpa only [inv_smul_smul] using hy'
  let i : BoundaryCutLift Gamma F z := ⟨(⟨c, hc⟩, delta),
    actual_near_cut_lift_is_boundary Gamma F hs hd z hz c hc delta b hb hsmall x hx hrad⟩
  let k := boundaryCutLiftComponent Gamma F z i
  let j := boundaryComponentLift Gamma F hs hd z hz k
  have hcj : j.val.1.val = c := actual_boundary_lift_class_eq_chosen Gamma F hs hd z hz i
  have hperiod : finiteCutBoundaryPeriod Gamma F hs hd z hz k = Classes.length Gamma c :=
    congrArg (Classes.length Gamma) hcj
  refine ⟨k, hperiod, ?_⟩
  change OrbitSurface.projection (pieceGroup Gamma F z) x ∈
    OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma j.val.1.val j.val.2).symm ''
        {p : Plane | |p.1| < physicalTrimmingRadius
          (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b + 1})
  rw [hperiod, ← actual_boundary_lift_tube_eq_chosen Gamma F hs hd z hz i (R + 1)]
  exact ⟨x, ⟨e x, hrad, e.symm_apply_apply x⟩, rfl⟩

end WP.V5.Stage1.FermiCollar
