import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Orbital
import Papers.WP.Proof.Spectral.Huang.OrbitalPartition.Definitions
import Papers.WP.Proof.Local.SingletonFilling.Catalogue
import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.CutFillingPrimitive
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CarrierSourceExistence WP.V5.Stage1.PrimitiveNetwork
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local.SupportConjugation WP.V5.OrbitalPartition
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

include W0 h in
/-- Once-only deterministic grouping of the ORIGINAL complete nonsimple
orbital statistic over genuine complete star records. ONE actual carrier
assignment precedes every cutoff/test, and the finite record pool depends
only on the original short primitive catalogue. No selector, finite-support,
recording identity or WP law is assumed. All real signed tests are retained. -/
theorem exists_nonsimple_record_partition :
    ∃(SP:SupportingPieceClassics B hc)
      (c:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma}→CarrierImage B hc SP)
      (r:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma}→StarRecord B hc l beta),
      (∀gamma,∃(P:IntrinsicPiece B) (_RP:IntrinsicRegionData B P) (_BP:IntrinsicBoundaryData B P),
        P.point '' intrinsicInterior P.model=(c gamma).val ∧
          MinimalCarrierImage B gamma.val (P.point '' intrinsicInterior P.model)) ∧
      (∀gamma,
        (recordPiece B hc l (r gamma).catalogue (r gamma).simple (r gamma).disjoint beta (r gamma).root).point ''
          intrinsicInterior (recordPiece B hc l (r gamma).catalogue (r gamma).simple (r gamma).disjoint beta (r gamma).root).model=
            (c gamma).val ∧
        ∀q:StarRecord B hc l beta,
          (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point ''
            intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model=(c gamma).val→q=r gamma) ∧
      ∀T:ℝ,
        let F:Finset {gamma:B.curves.Primitive // ¬SimpleTrace B gamma}:=
          (B.curves.short T).subtype (fun gamma=>¬SimpleTrace B gamma)
        let qs:=F.image r
        ∀f:ℝ→ℝ,
          (nonsimpleOrbital B f T=∑q∈qs,(∑alpha∈((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.short T).filter (FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary),
          ∑nu∈Finset.Icc 1 ⌊T/(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha⌋₊,
            (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha*f ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha/2))) ∧
          ∀q:StarRecord B hc l beta,q∉qs→(∑alpha∈((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.short T).filter (FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary),
          ∑nu∈Finset.Icc 1 ⌊T/(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha⌋₊,
            (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha*f ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha/2))=0 :=by
  let SP:=WP.V5.Stage1.FinitePrimitive.originalSupportingPieces B hc l
  let c (gamma:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma}):CarrierImage B hc SP:=
    ⟨(actualNonsimpleSupport B hc l gamma.val gamma.property).piece.point ''
      intrinsicInterior (actualNonsimpleSupport B hc l gamma.val gamma.property).piece.model,
      ⟨{gamma.val},(WP.V5.SingletonFilling.singleton_filled_images_iff B hc h SP l gamma.val _).mpr
        ⟨gamma.property,rfl⟩⟩⟩
  have hReal (gamma:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma}):
      ∃(P:IntrinsicPiece B) (_RP:IntrinsicRegionData B P) (_BP:IntrinsicBoundaryData B P),
        P.point '' intrinsicInterior P.model=(c gamma).val ∧
          MinimalCarrierImage B gamma.val (P.point '' intrinsicInterior P.model):=by
    let P:=actualNonsimpleSupport B hc l gamma.val gamma.property
    refine ⟨P.piece,P.region,P.boundary,rfl,P.contains gamma.val (Finset.mem_singleton_self _),?_⟩
    intro Q RQ BQ hQ
    apply P.minimal Q RQ BQ
    intro delta hd0
    have he:delta=gamma.val:=Finset.mem_singleton.mp hd0
    subst delta
    exact hQ
  have hPred (delta:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma})
      (q:StarRecord B hc l beta) :
      MinimalCarrierImage B delta.val ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point '' intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model) ↔
        carrierRecord B hc l beta SP (c delta)=q:=by
    obtain ⟨P,RP,BP,hP,hMin⟩:=hReal delta
    let Q:=(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)
    let kappa:=nativeEdges B hc l q.catalogue
    let hi:=nativeEdges_injective B hc l q.catalogue
    let hS:=nativeEdges_simple B hc l q.catalogue q.simple
    let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
    let RQ:=pieceAt_region B hc l kappa hi hS hD beta q.root
    let BQ:=pieceAt_boundaryData B hc l kappa hi hS hD beta q.root
    constructor
    · intro hMinQ
      have hQP:Q.point '' intrinsicInterior Q.model=P.point '' intrinsicInterior P.model:=
        Subset.antisymm (hMinQ.2 P RP BP hMin.1) (hMin.2 Q RQ BQ hMinQ.1)
      have hY:Q.point '' intrinsicInterior Q.model=(c delta).val:=hQP.trans hP
      have hcat:=normalized_catalogue B hc l SP (c delta) Q RQ BQ hY
      have hCode:carrierCode B hc l beta SP (c delta)=recordCode B hc l q.catalogue q.simple q.disjoint beta q.root:=by
        apply code_eq_of_image_eq B hc l
        · exact hcat.trans (record_catalogue B hc l q.catalogue q.simple q.disjoint beta q.root q.allIncident)
        · rw [codeImage_carrierCode,record_code_image]
          exact hY.symm
        · rw [codeImage_carrierCode,←normalized_image B hc l SP (c delta)]
          exact normalized_nonempty B hc l SP (c delta)
      exact starRawCode_injective B hc l beta hCode
    · intro he
      have hCode:=congrArg (starRawCode B hc l beta) he
      change carrierCode B hc l beta SP (c delta)=recordCode B hc l q.catalogue q.simple q.disjoint beta q.root at hCode
      have hY:(c delta).val=Q.point '' intrinsicInterior Q.model:=by
        rw [←codeImage_carrierCode B hc l beta SP (c delta),hCode,record_code_image]
      exact hY ▸ hP ▸ hMin
  let r (gamma:{gamma:B.curves.Primitive // ¬SimpleTrace B gamma}):StarRecord B hc l beta:=
    carrierRecord B hc l beta SP (c gamma)
  refine ⟨SP,c,r,hReal,?_,?_⟩
  · intro gamma
    have hImage:(recordPiece B hc l (r gamma).catalogue (r gamma).simple (r gamma).disjoint beta (r gamma).root).point ''
        intrinsicInterior (recordPiece B hc l (r gamma).catalogue (r gamma).simple (r gamma).disjoint beta (r gamma).root).model=
          (c gamma).val:=by
      rw [←record_code_image]
      exact codeImage_carrierCode B hc l beta SP (c gamma)
    refine ⟨hImage,?_⟩
    intro q hQ
    obtain ⟨P,_RP,_BP,hP,hMin⟩:=hReal gamma
    have hM:MinimalCarrierImage B gamma.val (c gamma).val:=hP ▸ hMin
    exact ((hPred gamma q).mp (hQ.symm ▸ hM)).symm
  intro T
  dsimp only
  intro f
  let F:Finset {gamma:B.curves.Primitive // ¬SimpleTrace B gamma}:=
    (B.curves.short T).subtype (fun gamma=>¬SimpleTrace B gamma)
  let qc:=r
  let qs:=F.image qc
  let weight (gamma:B.curves.Primitive):ℝ:=∑nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
    B.curves.length gamma*f ((nu:ℝ)*B.curves.length gamma)/Real.sinh ((nu:ℝ)*B.curves.length gamma/2)
  let orbital (q:StarRecord B hc l beta):ℝ:=(∑alpha∈((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.short T).filter (FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary),
          ∑nu∈Finset.Icc 1 ⌊T/(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha⌋₊,
            (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha*f ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha/2))
  have hOrb (q:StarRecord B hc l beta):orbital q=∑delta∈F.filter (fun delta=>qc delta=q),weight delta.val:=by
    rw [show orbital q= _ from record_orbital_eq_ambient_minimum W0 B hc h l beta q f T]
    symm
    apply Finset.sum_bij (fun delta _=>delta.val)
    · intro delta hd0
      obtain ⟨hdF,hdQ⟩:=Finset.mem_filter.mp hd0
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hdF,delta.property,(hPred delta q).mpr hdQ⟩
    · intro delta _hd eta _he hEq
      exact Subtype.ext hEq
    · intro delta hd0
      obtain ⟨hdT,hdNS,hdMin⟩:=Finset.mem_filter.mp hd0
      exact ⟨⟨delta,hdNS⟩,Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr hdT,(hPred ⟨delta,hdNS⟩ q).mp hdMin⟩,rfl⟩
    · intro delta _hd
      rfl
  have hRaw:nonsimpleOrbital B f T=∑delta∈F,weight delta.val:=by
    symm
    apply Finset.sum_bij (fun delta _=>delta.val)
    · intro delta hd0
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hd0,delta.property⟩
    · intro delta _hd eta _he hEq
      exact Subtype.ext hEq
    · intro delta hd0
      obtain ⟨hdT,hdNS⟩:=Finset.mem_filter.mp hd0
      exact ⟨⟨delta,hdNS⟩,Finset.mem_subtype.mpr hdT,rfl⟩
    · intro delta _hd
      rfl
  constructor
  · change nonsimpleOrbital B f T=∑q∈qs,orbital q
    calc
      _=∑delta∈F,weight delta.val:=hRaw
      _=∑q∈qs,∑delta∈F.filter (fun delta=>qc delta=q),weight delta.val:=
        (Finset.sum_fiberwise_of_maps_to (fun delta hd0=>Finset.mem_image_of_mem qc hd0)
          (fun delta=>weight delta.val)).symm
      _=∑q∈qs,orbital q:=Finset.sum_congr rfl (fun q _hq=>(hOrb q).symm)
  · intro q hq
    change orbital q=0
    rw [hOrb q]
    apply Finset.sum_eq_zero
    intro delta hd0
    obtain ⟨hdF,hdQ⟩:=Finset.mem_filter.mp hd0
    exact (hq (hdQ ▸ Finset.mem_image_of_mem qc hdF)).elim

end WP.V5.CutFillingPrimitive
