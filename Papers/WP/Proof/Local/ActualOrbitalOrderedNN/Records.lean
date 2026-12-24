import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Nonnegative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalOrderedNN
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.OrbitalWindow
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
include W0 h in
/-- The original nonnegative nonsimple statistic equals the sum over
ALL actual true records. Finite support is an OWN output of the original
short-primitive partition, not a summability or law premise. -/
theorem original_nonsimple_eq_record_nn (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) :
    ENNReal.ofReal (nonsimpleOrbital B f T)=
      ∑'q:StarRecord B hc l beta,ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  obtain ⟨SP,c,r,_hReal,_hRecord,hParts⟩:=
    WP.V5.CutFillingPrimitive.exists_nonsimple_record_partition W0 B hc h l beta
  let F:Finset {gamma:B.curves.Primitive // ¬SimpleTrace B gamma}:=
    (B.curves.short T).subtype (fun gamma=>¬SimpleTrace B gamma)
  let qs:=F.image r
  let orbital (q:StarRecord B hc l beta):ℝ:=(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))
  have hp:=hParts T f
  have hs:nonsimpleOrbital B f T=∑q∈qs,orbital q:=hp.1
  have hz:∀q:StarRecord B hc l beta,q∉qs→ orbital q=0:=hp.2
  change ENNReal.ofReal (nonsimpleOrbital B f T)=∑'q,ENNReal.ofReal (orbital q)
  have hnon:∀q∈qs,0≤orbital q:=by
    intro q _hq
    exact literal_orbital_nonnegative
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary f T hf
  have ho:=ENNReal.ofReal_sum_of_nonneg (s:=qs) (f:=orbital) hnon
  rw [hs,ho]
  symm
  apply tsum_eq_sum
  intro q hq
  rw [hz q hq,ENNReal.ofReal_zero]

end WP.V5.OrbitalOrderedNN
