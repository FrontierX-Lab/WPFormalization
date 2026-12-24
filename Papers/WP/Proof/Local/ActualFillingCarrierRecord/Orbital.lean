import Papers.WP.Proof.Local.ActualFillingCarrierRecord.Inverse

/-! Literal physical AH, including ALL positive repetitions, triggers the
unique ORIGINAL carrier of the SAME true star record. No matrix tuple
fibre/nonzero identification, sign, smoothness or new bound is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.FillingCarrierRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.BoundedCodes WP.V5.CutFullSupport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- ONE actual creator before ALL records, tests and cutoffs. The formula
is the original finite FullFilling sum with physical ell/sinh(nu*ell/2),
not the oriented half-sum and not the j=1 matrix tuple functional. -/
theorem exists_nonzero_orbital_record_inverse
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) :
    ∃SP:SupportingPieceClassics B hc,∀q:StarRecord B hc l beta,∀(f:ℝ→ℝ)(T:ℝ),
      let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      (∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))≠0 →
      ∃!Y:CarrierImage B hc SP,carrierRecord B hc l beta SP Y=q :=by
  obtain ⟨SP,hSP⟩:=exists_fullFilling_record_inverse W0 B hc h l beta
  refine ⟨SP,?_⟩
  intro q f T
  dsimp only
  intro hsum
  obtain ⟨alpha,ha,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact hSP q ⟨alpha,(Finset.mem_filter.mp ha).2⟩

end WP.V5.FillingCarrierRecord
