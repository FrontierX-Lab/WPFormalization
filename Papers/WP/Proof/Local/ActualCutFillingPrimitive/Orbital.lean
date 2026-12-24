import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Converse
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
open WP.V5.Stage1.CarrierSourceExistence
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta)

include W0 h in
/-- Literal actual-record FullFilling equals original nonsimplicity plus
its pure SAME physical minimal-support predicate. All labels/loop sides remain. -/
theorem record_fullFilling_iff_minimum (alpha:(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.Primitive) :
    FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary alpha ↔
      ¬SimpleTrace B ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).primitiveProjection alpha) ∧
        MinimalCarrierImage B ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).primitiveProjection alpha)
          ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point '' intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model) :=by
  let kappa:=nativeEdges B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa (nativeEdges_injective B hc l q.catalogue) hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  exact sourcePiece_fullFilling_iff_minimum B hc l FN
    (MarkedCut.orderedCut_simple l.group kappa hS)
    (MarkedCut.orderedCut_disjoint l.group kappa hD) z hz W0 h alpha

include W0 h in
/-- Exact finite ALL-positive-repetition orbital identity on ANY actual
true star root, as the ORIGINAL ambient nonsimple classes with that SAME
physical minimum. No supplied orbital identity, primitive bijection or
numerical tag; signed arbitrary tests and real cutoffs are retained. -/
theorem record_orbital_eq_ambient_minimum (f:ℝ→ℝ) (T:ℝ) :
    (∑ alpha∈((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.short T).filter (FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary),
      ∑ nu∈Finset.Icc 1 ⌊T/(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha⌋₊,
        (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha*f ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha)/
          Real.sinh ((nu:ℝ)*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha/2))=
    ∑ gamma∈(B.curves.short T).filter (fun gamma=>¬SimpleTrace B gamma ∧
        MinimalCarrierImage B gamma ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point '' intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model)),
      ∑ nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
        B.curves.length gamma*f ((nu:ℝ)*B.curves.length gamma)/
          Real.sinh ((nu:ℝ)*B.curves.length gamma/2) :=by
  let Q:=(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)
  let kappa:=nativeEdges B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa (nativeEdges_injective B hc l q.catalogue) hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  let hsN:=MarkedCut.orderedCut_simple l.group kappa hS
  let hdN:=MarkedCut.orderedCut_disjoint l.group kappa hD
  apply Finset.sum_bij (fun alpha _=>Q.primitiveProjection alpha)
  · intro alpha ha
    obtain ⟨haT,hFF⟩:=Finset.mem_filter.mp ha
    obtain ⟨hNS,hMin⟩:=(record_fullFilling_iff_minimum W0 B hc h l beta q alpha).mp hFF
    refine Finset.mem_filter.mpr ⟨?_,hNS,hMin⟩
    apply (B.curves.mem_short T _).mpr
    change B.curves.length (Q.primitiveProjection alpha)≤T
    rw [Q.length_preserved alpha]
    exact (Q.model.curves.mem_short T alpha).mp haT
  · intro alpha ha delta hd0 he
    obtain ⟨hNS,_⟩:=(record_fullFilling_iff_minimum W0 B hc h l beta q alpha).mp (Finset.mem_filter.mp ha).2
    obtain ⟨hNSd,_⟩:=(record_fullFilling_iff_minimum W0 B hc h l beta q delta).mp (Finset.mem_filter.mp hd0).2
    have hA:=sourcePiece_nonsimple_interior B hc l FN hsN hdN z hz alpha hNS
    have hD0:=sourcePiece_nonsimple_interior B hc l FN hsN hdN z hz delta hNSd
    exact sourcePiece_projection_injOn_interior B hc l FN hsN hdN z hz hA hD0 he
  · intro gamma hg
    obtain ⟨hgT,hNS,hMin⟩:=Finset.mem_filter.mp hg
    obtain ⟨alpha,ha⟩:=Q.lift_interior gamma hMin.1
    have hNSa:¬SimpleTrace B (Q.primitiveProjection alpha):=ha.symm ▸ hNS
    have hMinA:MinimalCarrierImage B (Q.primitiveProjection alpha)
        (Q.point '' intrinsicInterior Q.model):=ha.symm ▸ hMin
    have hFF:FullFilling Q.model Q.boundary alpha:=
      (record_fullFilling_iff_minimum W0 B hc h l beta q alpha).mpr ⟨hNSa,hMinA⟩
    refine ⟨alpha,Finset.mem_filter.mpr ⟨?_,hFF⟩,ha⟩
    apply (Q.model.curves.mem_short T alpha).mpr
    change Q.model.curves.length alpha≤T
    rw [←Q.length_preserved alpha,ha]
    exact (B.curves.mem_short T gamma).mp hgT
  · intro alpha _ha
    simp only [Q.length_preserved alpha]
    rfl

end WP.V5.CutFillingPrimitive
