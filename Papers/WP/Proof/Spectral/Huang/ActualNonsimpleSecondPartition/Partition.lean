import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Fibres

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
open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u0,v0} Psi}
 {H:HyperbolicCurveGeometry.{u0,v0,w0} G}{A:AmbientRealization H}
 {hcA:CompleteAmbient A}{SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)
 (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)

include W0 h in
/-- ONE actual physical carrier/record assignment, BEFORE all cutoffs,
tests and arbitrary physical interactions, gives the exact ordered-pair
pushforward. Its geometry is supplied by the real prior constructor. -/
theorem exists_actual_weighted_record_pair_partition:
 ∃(SP:SupportingPieceClassics B hc)
  (c:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}→CarrierImage B hc SP)
  (r:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}→StarRecord B hc l beta),
 (∀gamma,∃(P:IntrinsicPiece B)(_RP:IntrinsicRegionData B P)(_BP:IntrinsicBoundaryData B P),
  P.point '' intrinsicInterior P.model=(c gamma).val ∧
  MinimalCarrierImage B gamma.val (P.point '' intrinsicInterior P.model)) ∧
 (∀gamma,recordImage B hc l beta (r gamma)=(c gamma).val ∧
  ∀q:StarRecord B hc l beta,recordImage B hc l beta q=(c gamma).val→q=r gamma) ∧
 (∀gamma delta,Disjoint (c gamma).val (c delta).val ↔
  Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val)) ∧
 ∀(T:ℝ)(f g:ℝ→ℝ)(K:Set B.surface.Point→Set B.surface.Point→ℝ),
 (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
  K (c gamma).val (c delta).val*primitiveWeight B f T gamma.val*primitiveWeight B g T delta.val)=
 ∑q∈(nonsimpleCatalogue B T).image r,∑s∈(nonsimpleCatalogue B T).image r,
  K (recordImage B hc l beta q) (recordImage B hc l beta s)*
   recordWeight B hc l beta q f T*recordWeight B hc l beta s g T:=by
 obtain ⟨SP,c,r,hReal,hRecord,_hPart⟩:=
  WP.V5.CutFillingPrimitive.exists_nonsimple_record_partition W0 B hc h l beta
 have hR:∀gamma,recordImage B hc l beta (r gamma)=(c gamma).val ∧
  ∀q:StarRecord B hc l beta,recordImage B hc l beta q=(c gamma).val→q=r gamma:=hRecord
 refine ⟨SP,c,r,hReal,hR,?_,?_⟩
 · intro gamma delta
   exact assignment_disjoint_iff B hc l SP c hReal gamma delta
 · intro T f g K
   exact weighted_pair_sum W0 B hc h l beta SP c r hReal hR f g T K

include W0 h in
/-- The ORIGINAL unbased nonsimple orbital product splits into genuine
disjoint-interior record pairs and actual intersecting/coincident primitive
images. ALL nu, signed weights, diagonal and ordered multiplicity remain.
There is no two-carrier exchange factor or pool-cardinality majorant. -/
theorem exists_actual_nonsimple_product_partition:
 ∃r:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}→StarRecord B hc l beta,
 ∀(T:ℝ)(f g:ℝ→ℝ),
 nonsimpleOrbital B f T*nonsimpleOrbital B g T=
 (∑q∈(nonsimpleCatalogue B T).image r,∑s∈(nonsimpleCatalogue B T).image r,
   if Disjoint (recordImage B hc l beta q) (recordImage B hc l beta s) then
    recordWeight B hc l beta q f T*recordWeight B hc l beta s g T else 0)+
 (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
   if ¬Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
    primitiveWeight B f T gamma.val*primitiveWeight B g T delta.val else 0):=by
 obtain ⟨SP,c,r,_hReal,_hRecord,hGeom,hWeight⟩:=
  exists_actual_weighted_record_pair_partition W0 B hc h l beta
 refine ⟨r,?_⟩
 intro T f g
 have hDisj:=hWeight T f g (fun U V=>if Disjoint U V then 1 else 0)
 simp_rw [hGeom] at hDisj
 simp only [ite_mul,one_mul,zero_mul] at hDisj
 rw [←hDisj,nonsimple_product_eq_primitive_pairs,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro gamma _
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro delta _
 by_cases hd:Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val)
 · simp only [hd,not_true_eq_false,ite_true,ite_false,add_zero]
 · simp only [hd,not_false_eq_true,ite_true,ite_false,zero_add]

end WP.V5.NSSecond
