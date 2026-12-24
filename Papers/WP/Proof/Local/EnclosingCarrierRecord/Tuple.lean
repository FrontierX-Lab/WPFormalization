import Papers.WP.Proof.Local.RecordSheet.Actual
import Papers.WP.Proof.Local.OverlapUnion.LiftMonotonic
import Papers.WP.Proof.Local.OverlapRoots.EnclosingLift
import Papers.WP.Proof.Local.FixedTuple.Conjugation
import Papers.WP.Proof.Local.PreassignedCut.Budget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.EnclosingRecord
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.ClusterHulls
open WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Stage1.CoherentLift
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- A full original tuple/root in a smaller actual carrier transports into
THE preassigned record of any actual enclosing physical carrier. Its own
window, primitivity and order are retained. No full-support/group/radius
result is supplied as a premise. -/
theorem actual_cluster_tuple_into_preassigned_record {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (P SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h (shortBasedWords a) D)
    (ha : ∀i,a i∈subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D P s))
    (haPrim : ∀i,IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (haInj : Function.Injective a) (Y : CarrierImage B hc SP)
    (hSub : filledInterior B hc h (shortBasedWords a) D P s⊆Y.val)
    (x : ℍ) (R : ℝ) (hR : 0≤ R) (hWindow : ∀i,dist x (a i•x)≤ R) :
    let q:=carrierRecord B hc l beta SP Y
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    ∃d : sourceDeck B.surface,
      B.surface.project ((d : PSL2)⁻¹•x)=B.surface.project x ∧
      infDist ((d : PSL2)⁻¹•x) S.domain≤ R/2 ∧
      (∀i,IsPrimitiveIn (sourceDeck S) ((d : PSL2)⁻¹*a i*(d : PSL2))) ∧
      Function.Injective (fun i=>(d : PSL2)⁻¹*a i*(d : PSL2)) ∧
      ∀i,dist ((d : PSL2)⁻¹•x)
        (((d : PSL2)⁻¹*a i*(d : PSL2))•((d : PSL2)⁻¹•x))≤ R :=by
  let q:=carrierRecord B hc l beta SP Y
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  let y:=referencePoint B hc h (shortBasedWords a) D P s
  have hy : B.surface.project y∈Y.val:=hSub (referencePoint_mem B hc h (shortBasedWords a) D P s)
  obtain ⟨dSL,hDomain,hStab⟩:=RecordSheet.actual_carrier_record_sheet_and_group B hc l beta SP h Y y hy
  let d : sourceDeck B.surface:=l.equivalence dSL
  have hdact (v : ℍ) : (d : PSL2)•v=dSL•v:=lift_action (sourceDeck B.surface) l dSL v
  have hDom : (d : PSL2) • S.domain=closure (connectedComponentIn (B.surface.project ⁻¹' Y.val) y):=by
    change (fun v : ℍ=>(d : PSL2)•v) '' S.domain=_
    simpa only [hdact] using hDomain
  have hMono:=OverlapUnion.actual_preimage_component_stabilizer_mono B hc h
    (filledInterior B hc h (shortBasedWords a) D P s) Y.val hSub y
    (referencePoint_mem B hc h (shortBasedWords a) D P s)
  have hMem (i : Fin j) : (d : PSL2)⁻¹*a i*(d : PSL2)∈sourceDeck S:=by
    obtain ⟨b,hb,he⟩:=Subgroup.mem_map.mp (ha i)
    let k:=l.equivalence.symm b
    have hkact (v : ℍ) : k•v=(b : PSL2)•v:=by
      change (k : SL(2,ℝ))•v=(b : PSL2)•v
      rw [←lift_action (sourceDeck B.surface) l k v]
      simp only [k,MulEquiv.apply_symm_apply]
    have hbBig : b • connectedComponentIn (B.surface.project ⁻¹' Y.val) y=
        connectedComponentIn (B.surface.project ⁻¹' Y.val) y:=hMono hb
    have hkBig : k • connectedComponentIn (B.surface.project ⁻¹' Y.val) y=
        connectedComponentIn (B.surface.project ⁻¹' Y.val) y:=by
      change (fun v : ℍ=>k•v) '' _=_
      change (fun v : ℍ=>(b : PSL2)•v) '' connectedComponentIn (B.surface.project ⁻¹' Y.val) y=_ at hbBig
      simpa only [hkact] using hbBig
    have hm:=(hStab k).mp hkBig
    have hi : (b : PSL2)=a i:=he
    simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,k,MulEquiv.apply_symm_apply,
      hi,d] using hm
  have hLe : sourceDeck S≤ sourceDeck B.surface:=by
    let kappa:=nativeEdges B hc l q.catalogue
    exact WP.V5.PreassignedCut.source_native_deck_le B hc l (MarkedCut.orderedCut l.group kappa)
      (MarkedCut.orderedCut_simple l.group kappa (nativeEdges_simple B hc l q.catalogue q.simple))
      (MarkedCut.orderedCut_disjoint l.group kappa (nativeEdges_disjoint B hc l q.catalogue q.disjoint))
      (componentPoint B hc l kappa (nativeEdges_injective B hc l q.catalogue)
        (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint)
        beta q.root) (GlobalFactory.lift_mem l.group _ _)
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · have he:=project_deck B hc ((sourceDeckEquiv B.surface) d)⁻¹ x
    simpa only [←map_inv,sourceDeckEquiv_action,Subgroup.coe_inv] using he
  · have hBound:=OverlapRoots.actual_cluster_tuple_root_confined_to_enclosing_lift
      B hc h l a D P s ha Y.val hSub x R hR hWindow
    have hi:=infDist_image (x:=(d : PSL2)⁻¹•x) (t:=S.domain) (isometry_smul ℍ (d : PSL2))
    rw [smul_inv_smul] at hi
    change infDist x ((d : PSL2)•S.domain)=_ at hi
    rw [hDom] at hi
    exact hi.symm.trans_le hBound
  · intro i
    let di : Deck (sourceGroup B.surface h):=⟨(d : PSL2)⁻¹,(sourceDeck B.surface).inv_mem d.property⟩
    have hp:=WP.V5.Local.FixedTuple.primitive_conjugate (sourceGroup B.surface h) di (a i) (haPrim i)
    have hp' : IsPrimitiveIn (sourceDeck B.surface) ((d : PSL2)⁻¹*a i*(d : PSL2)):=by
      simpa only [di,inv_inv,sourceGroup,SubgroupState.group] using hp
    exact ⟨hMem i,hp'.2.1,fun b hb m hm he=>hp'.2.2 b (hLe hb) m hm he⟩
  · intro i k hik
    apply haInj
    apply (MulAut.conj ((d : PSL2)⁻¹)).injective
    simpa only [MulAut.conj_apply,inv_inv] using hik
  · intro i
    simpa only [mul_smul,smul_inv_smul,(isometry_smul ℍ ((d : PSL2)⁻¹)).dist_eq] using hWindow i

end WP.V5.Stage1.EnclosingRecord
