import Papers.WP.Proof.Local.ActualFillingAreaCap.Record
import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.FillingAreaCap
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta)

/-- A genuinely single connected cut component has the WHOLE ambient
area, including any nonseparating cut loops and their two formal sides. -/
theorem single_component_area
    (hOne:(recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components=1) :
    (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.surface.area univ=
      B.surface.area univ :=by
  have hPart:=area_partition B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue)
    (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta
  have hSub:Subsingleton (Fin (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components):=by
    rw [hOne]
    infer_instance
  apply Eq.symm
  refine hPart.trans ?_
  change (∑ c:Fin (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components,
    (recordPiece B hc l q.catalogue q.simple q.disjoint beta c).model.surface.area univ)=_
  apply Finset.sum_eq_single q.root
  · intro c _ hcq
    exact (hcq (hSub.elim c q.root)).elim
  · intro hn
    exact (hn (Finset.mem_univ q.root)).elim

include W0 h in
/-- Exact all-repetition zero-exterior support exclusion, with no k>=1
assumption and no discarded loop boundary slots. -/
theorem single_component_orbital_zero (f:ℝ→ℝ) (T:ℝ)
    (hOne:(recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components=1)
    (hLarge:4*T<(B.surface.area univ).toReal) :
    (let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑ alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
        ∑ nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
          Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0 :=by
  apply record_orbital_zero_of_large_area W0 B hc h l beta q f T
  rwa [single_component_area B hc l beta q hOne]

include W0 h in
/-- The original 2T/pi Euler threshold follows from ACTUAL Gauss--Bonnet,
not from an arbitrary profile tag or a new vanishing field. -/
theorem single_component_orbital_zero_of_euler (f:ℝ→ℝ) (T:ℝ)
    (hOne:(recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components=1)
    (hLarge:2*T/Real.pi<(B.negativeEuler:ℝ)) :
    (let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑ alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
        ∑ nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
          Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0 :=by
  apply single_component_orbital_zero W0 B hc h l beta q f T hOne
  rw [B.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  have hb:2*T<(B.negativeEuler:ℝ)*Real.pi:=(div_lt_iff₀ Real.pi_pos).mp hLarge
  nlinarith

end WP.V5.FillingAreaCap
