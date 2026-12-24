import Papers.WP.Proof.Local.EnclosingCarrierRecord.Tuple
import Papers.WP.Proof.Local.EnclosingCarrierRecord.OverlapPool
import Papers.WP.Proof.Local.JointPerimeter.Catalogue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.EnclosingRecord
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.BasedCarrier WP.V5.Local.TupleAnnular WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- Source geometric/counting interface: BOTH original reference tuples
and physical roots enter ONE bounded ORIGINAL carrier's PREASSIGNED record.
Exact 4 Lambda budgets, R/2 confinement, primitivity, order and windows are
proved internally. This is not yet the once-only two-coset integral cover. -/
theorem overlapping_reference_tuples_enter_same_bounded_record {j : ℕ} (hj : 1≤j)
    (a b : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords b))
    (P Q SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h (shortBasedWords a) D)
    (t : SupportCluster B hc h (shortBasedWords b) E)
    (ha : ∀i,a i∈subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D P s))
    (hb : ∀i,b i∈subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords b) E Q t))
    (haPrim : ∀i,IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (hbPrim : ∀i,IsPrimitiveIn (sourceGroup B.surface h).val.group (b i))
    (haInj : Function.Injective a) (hbInj : Function.Injective b)
    (hOver : (filledInterior B hc h (shortBasedWords a) D P s∩
      filledInterior B hc h (shortBasedWords b) E Q t).Nonempty)
    (x y : ℍ) (R : ℝ) (hWinA : ∀i,dist x (a i•x)≤R) (hWinB : ∀i,dist y (b i•y)≤R) :
    let Lambda:=2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
    ∃Y : PhysicalBoundedCarrier B hc SP (4*Lambda) (4*Lambda),
      (filledInterior B hc h (shortBasedWords a) D P s∪
        filledInterior B hc h (shortBasedWords b) E Q t)⊆Y.val.val ∧
      let q:=carrierRecord B hc l beta SP Y.val
      let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
      ∃d e : sourceDeck B.surface,
        (B.surface.project ((d : PSL2)⁻¹•x)=B.surface.project x ∧
          infDist ((d : PSL2)⁻¹•x) S.domain≤R/2 ∧
          (∀i,IsPrimitiveIn (sourceDeck S) ((d : PSL2)⁻¹*a i*(d : PSL2))) ∧
          Function.Injective (fun i=>(d : PSL2)⁻¹*a i*(d : PSL2)) ∧
          ∀i,dist ((d : PSL2)⁻¹•x)
            (((d : PSL2)⁻¹*a i*(d : PSL2))•((d : PSL2)⁻¹•x))≤R) ∧
        (B.surface.project ((e : PSL2)⁻¹•y)=B.surface.project y ∧
          infDist ((e : PSL2)⁻¹•y) S.domain≤R/2 ∧
          (∀i,IsPrimitiveIn (sourceDeck S) ((e : PSL2)⁻¹*b i*(e : PSL2))) ∧
          Function.Injective (fun i=>(e : PSL2)⁻¹*b i*(e : PSL2)) ∧
          ∀i,dist ((e : PSL2)⁻¹•y)
            (((e : PSL2)⁻¹*b i*(e : PSL2))•((e : PSL2)⁻¹•y))≤R) :=by
  have hR : 0≤R:=(dist_nonneg (x:=x) (y:=a ⟨0,by omega⟩•x)).trans (hWinA ⟨0,by omega⟩)
  let Lambda:=2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
  let Ps:=clusterSupport B hc h (shortBasedWords a) D P s.val s.property
  let Pt:=clusterSupport B hc h (shortBasedWords b) E Q t.val t.property
  obtain ⟨Y,hContains,_Pu,_hY,_hConn,_hPos,_hType,_hComplex⟩:=
    actual_overlapping_supports_enter_counted_pool B hc l SP
      (clusterCurves B hc h (shortBasedWords a) D s.val)
      (clusterCurves B hc h (shortBasedWords b) E t.val) Ps Pt
      (clusterCurves_preconnected B hc h (shortBasedWords a) D s.val)
      (clusterCurves_preconnected B hc h (shortBasedWords b) E t.val)
      s.property hOver Lambda
      (WP.V5.JointPerimeter.tuple_cluster_length_at_le B hc h a D x R hR hWinA s.val)
      (WP.V5.JointPerimeter.tuple_cluster_length_at_le B hc h b E y R hR hWinB t.val)
  obtain ⟨d,hd⟩:=actual_cluster_tuple_into_preassigned_record B hc h l beta a D P SP s ha
    haPrim haInj Y.val (fun _ hz=>hContains (Or.inl hz)) x R hR hWinA
  obtain ⟨e,he⟩:=actual_cluster_tuple_into_preassigned_record B hc h l beta b E Q SP t hb
    hbPrim hbInj Y.val (fun _ hz=>hContains (Or.inr hz)) y R hR hWinB
  exact ⟨Y,hContains,d,e,hd,he⟩

end WP.V5.Stage1.EnclosingRecord
