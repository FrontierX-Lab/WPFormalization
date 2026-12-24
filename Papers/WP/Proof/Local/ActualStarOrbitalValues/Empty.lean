import Papers.WP.Proof.Local.StarOrbitalCutLaw.Source
import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.ActualPiece
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Ordered
import Papers.WP.Proof.Local.ActualFillingAreaCap.Single
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

/-! OWN zero-positive-slot/closed-root exclusion for SAME actual components.
No k>=1 intrinsic-fibre input is extended to the empty-boundary branch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.StarOrbitalValues
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.WindowRecords WP.V5.RootedWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- A root incident to every original edge but with no positive slot has
NO actual cut edges. Cusp slots alone do not witness an incident edge. -/
theorem allIncident_no_positive_implies_zero {n r:ℕ} (D:MulticurveCutData n r)
    (c:Fin D.components) (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (hNo:¬∃i,i∉zeroSlots D c) : r=0 :=by
  by_contra hr
  let e:Fin r:=⟨0,Nat.pos_of_ne_zero hr⟩
  obtain ⟨b,hb⟩:=hStar e
  exact hNo ((positive_slot_iff_halfside D c).mpr ⟨(e,b),hb⟩)

/-- Empty connected cut has exactly one component when a root exists. -/
theorem connected_zero_components_one {n r:ℕ} (D:MulticurveCutData n r)
    (c:Fin D.components) (hConn:D.ConnectedWithin Finset.univ) (hr:r=0) :
    D.components=1 :=by
  have hb:=WP.V5.Stage1.CarrierCut.connected_components_le D hConn
  have hc:=c.isLt
  omega

/-- The actual ambient area is large in the original fixed-complexity
large-genus regime, by SAME-model topology and Gauss--Bonnet, not a budget field. -/
theorem ambient_area_large {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H)
    (g n:ℕ) (X:G.Moduli g n (fun _=>0)) (T:ℝ) (hT:0≤T)
    (hg:2*T/Real.pi+2<(g:ℝ)) :
    4*T<((A.model g n X).surface.area univ).toReal :=by
  let B:=A.model g n X
  have hgB:B.genus=g:=(A.topology g n X).1
  have hnB:B.cusps=n:=(A.topology g n X).2
  have hbB:B.boundaries=0:=A.cusped g n X
  have heNat:B.negativeEuler+2=2*g+n:=by
    simpa only [hgB,hnB,hbB,Nat.add_zero] using B.euler_eq
  have he:(B.negativeEuler:ℝ)+2=2*(g:ℝ)+(n:ℝ):=by exact_mod_cast heNat
  have ht:0≤2*T/Real.pi:=div_nonneg (mul_nonneg (by norm_num) hT) Real.pi_pos.le
  have hm:2*T/Real.pi<(B.negativeEuler:ℝ):=by
    have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
    linarith
  have hp:2*T<(B.negativeEuler:ℝ)*Real.pi:=(div_lt_iff₀ Real.pi_pos).mp hm
  rw [B.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  nlinarith

/-- The zero-edge actual record has the full ambient area and zero AH in
that physical regime. Closed/root k0 is genuinely handled, never omitted. -/
theorem zero_edge_record_orbital_zero
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
    (q:StarRecord B hc l beta) (hr:q.catalogue.card=0) (f:ℝ→ℝ) (T:ℝ)
    (hArea:4*T<(B.surface.area univ).toReal) :
    (let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
          Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0 :=by
  have hConn:(recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).ConnectedWithin Finset.univ:=
    cut_connected B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue)
      (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta
  have hOne:=connected_zero_components_one _ q.root hConn hr
  exact WP.V5.FillingAreaCap.single_component_orbital_zero W0 B hc h l beta q f T hOne hArea

/-- The ACTUAL empty-cut ordered-root NN value is zero in the same physical
area regime. Its canonical record is the proven whole-piece correspondence;
no zero-slot extension of the old k>=1 intrinsic leaf is used. -/
theorem zero_ordered_orbital_nn
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)) {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
    {W:ℝ} (a:OrderedRoot B hc l beta r W) (hr:r=0) (f:ℝ→ℝ) (T:ℝ)
    (hArea:4*T<(B.surface.area univ).toReal) :
    ENNReal.ofReal (let Q:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
          Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0 :=by
  let q:=canonicalRecord B hc l beta a
  have hcard:q.catalogue.card=0:=by
    change (windowCatalogue B a.1).card=0
    rw [windowCatalogue_card,hr]
  have hv:=WP.V5.OrbitalOrderedNN.ordered_orbital_eq_canonical_record B hc l beta r W a f T
  have hz:=zero_edge_record_orbital_zero W0 B hc h l beta q hcard f T hArea
  rw [hv]
  change ENNReal.ofReal (let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
    ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
      ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
        Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
          Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0
  rw [hz,ENNReal.ofReal_zero]

end WP.V5.StarOrbitalValues
