import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Weights

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.NSSecond
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u0,v0} Psi}
 {H:HyperbolicCurveGeometry.{u0,v0,w0} G}{A:AmbientRealization H}
 {hcA:CompleteAmbient A}{SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)
 (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)
 (SP:SupportingPieceClassics B hc)
 (c:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}→CarrierImage B hc SP)
 (r:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}→StarRecord B hc l beta)
 (hReal:∀gamma,∃(P:IntrinsicPiece B)(_RP:IntrinsicRegionData B P)(_BP:IntrinsicBoundaryData B P),
  P.point '' intrinsicInterior P.model=(c gamma).val ∧
  MinimalCarrierImage B gamma.val (P.point '' intrinsicInterior P.model))
 (hRecord:∀gamma,recordImage B hc l beta (r gamma)=(c gamma).val ∧
  ∀q:StarRecord B hc l beta,recordImage B hc l beta q=(c gamma).val→q=r gamma)

include l hReal in
/-- Actual original primitive trace event equals the SAME physical
carrier event, before all orbital tests and cutoff lengths. -/
theorem assignment_disjoint_iff
 (gamma delta:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}):
 Disjoint (c gamma).val (c delta).val ↔
  Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val):=by
 obtain ⟨P,RP,BP,hP,hMinP⟩:=hReal gamma
 obtain ⟨Q,RQ,BQ,hQ,hMinQ⟩:=hReal delta
 rw [←hP,←hQ]
 exact minimal_carriers_disjoint_iff B hc l gamma.val delta.val gamma.property delta.property
  P Q RP BP RQ BQ hMinP hMinQ

include hReal hRecord in
/-- Exact actual primitive-to-record fibre; no counting or WP field. -/
theorem minimum_iff_record (gamma:{gamma:B.curves.Primitive//¬SimpleTrace B gamma})
 (q:StarRecord B hc l beta):
 MinimalCarrierImage B gamma.val (recordImage B hc l beta q) ↔ r gamma=q:=by
 obtain ⟨P,RP,BP,hP,hMin⟩:=hReal gamma
 let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
 let kappa:=nativeEdges B hc l q.catalogue
 let hi:=nativeEdges_injective B hc l q.catalogue
 let hs:=nativeEdges_simple B hc l q.catalogue q.simple
 let hd:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
 let RQ:=pieceAt_region B hc l kappa hi hs hd beta q.root
 let BQ:=pieceAt_boundaryData B hc l kappa hi hs hd beta q.root
 constructor
 · intro hQ
   have he:=minimal_carrier_image_unique B gamma.val Q P RQ BQ RP BP hQ hMin
   have hY:recordImage B hc l beta q=(c gamma).val:=he.trans hP
   exact ((hRecord gamma).2 q hY).symm
 · intro he
   rw [←he,(hRecord gamma).1]
   exact hP ▸ hMin

include W0 h hReal hRecord in
/-- Exact signed ALL-nu fibre weight, not a cardinality majorant. -/
theorem recordWeight_eq_fibre (q:StarRecord B hc l beta)(f:ℝ→ℝ)(T:ℝ):
 recordWeight B hc l beta q f T=
 ∑gamma∈(nonsimpleCatalogue B T).filter (fun gamma=>r gamma=q),primitiveWeight B f T gamma.val:=by
 rw [recordWeight_eq_ambient_minimum W0 B hc h l beta q f T]
 symm
 apply Finset.sum_bij (fun gamma _=>gamma.val)
 · intro gamma hg
   obtain ⟨hgF,hgQ⟩:=Finset.mem_filter.mp hg
   exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hgF,gamma.property,
    (minimum_iff_record B hc l beta SP c r hReal hRecord gamma q).mpr hgQ⟩
 · intro gamma _ delta _ he
   exact Subtype.ext he
 · intro gamma hg
   obtain ⟨hgT,hNS,hMin⟩:=Finset.mem_filter.mp hg
   exact ⟨⟨gamma,hNS⟩,Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr hgT,
    (minimum_iff_record B hc l beta SP c r hReal hRecord ⟨gamma,hNS⟩ q).mp hMin⟩,rfl⟩
 · intro gamma _
   rfl

include W0 h hReal hRecord in
/-- Arbitrary physical interaction is preserved by the TRUE finite
record pushforward; no factors are dropped or bounded by pool cardinality. -/
theorem weighted_primitive_sum (f:ℝ→ℝ)(T:ℝ)(K:Set B.surface.Point→ℝ):
 (∑gamma∈nonsimpleCatalogue B T,K (c gamma).val*primitiveWeight B f T gamma.val)=
 ∑q∈(nonsimpleCatalogue B T).image r,K (recordImage B hc l beta q)*recordWeight B hc l beta q f T:=by
 let F:=nonsimpleCatalogue B T
 let qs:=F.image r
 calc
  _=∑q∈qs,∑gamma∈F.filter (fun gamma=>r gamma=q),
     K (c gamma).val*primitiveWeight B f T gamma.val:=
   (Finset.sum_fiberwise_of_maps_to (fun gamma hg=>Finset.mem_image_of_mem r hg)
    (fun gamma=>K (c gamma).val*primitiveWeight B f T gamma.val)).symm
  _=∑q∈qs,K (recordImage B hc l beta q)*
    ∑gamma∈F.filter (fun gamma=>r gamma=q),primitiveWeight B f T gamma.val:=by
   apply Finset.sum_congr rfl
   intro q _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro gamma hg
   have hgQ: r gamma=q:=(Finset.mem_filter.mp hg).2
   have hY:(c gamma).val=recordImage B hc l beta q:=by
    rw [←hgQ]
    exact (hRecord gamma).1.symm
   rw [hY]
  _=_:=by
   apply Finset.sum_congr rfl
   intro q _
   rw [recordWeight_eq_fibre W0 B hc h l beta SP c r hReal hRecord q f T]

include W0 h hReal hRecord in
/-- TWO independent genuine primitive fibres push forward EXACTLY,
retaining ordered carrier labels and an arbitrary signed physical K. -/
theorem weighted_pair_sum (f g:ℝ→ℝ)(T:ℝ)
 (K:Set B.surface.Point→Set B.surface.Point→ℝ):
 (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
  K (c gamma).val (c delta).val*primitiveWeight B f T gamma.val*primitiveWeight B g T delta.val)=
 ∑q∈(nonsimpleCatalogue B T).image r,∑s∈(nonsimpleCatalogue B T).image r,
  K (recordImage B hc l beta q) (recordImage B hc l beta s)*
   recordWeight B hc l beta q f T*recordWeight B hc l beta s g T:=by
 let F:=nonsimpleCatalogue B T
 let qs:=F.image r
 calc
  _=∑gamma∈F,(∑delta∈F,K (c gamma).val (c delta).val*primitiveWeight B g T delta.val)*
     primitiveWeight B f T gamma.val:=by
   apply Finset.sum_congr rfl
   intro gamma _
   rw [Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro delta _
   ring
  _=∑q∈qs,(∑delta∈F,K (recordImage B hc l beta q) (c delta).val*primitiveWeight B g T delta.val)*
    recordWeight B hc l beta q f T:=
   weighted_primitive_sum W0 B hc h l beta SP c r hReal hRecord f T
    (fun U=>∑delta∈F,K U (c delta).val*primitiveWeight B g T delta.val)
  _=∑q∈qs,(∑s∈qs,K (recordImage B hc l beta q) (recordImage B hc l beta s)*
    recordWeight B hc l beta s g T)*recordWeight B hc l beta q f T:=by
   apply Finset.sum_congr rfl
   intro q _
   rw [weighted_primitive_sum W0 B hc h l beta SP c r hReal hRecord g T
    (K (recordImage B hc l beta q))]
  _=_:=by
   apply Finset.sum_congr rfl
   intro q _
   rw [Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro s _
   ring

end WP.V5.NSSecond
