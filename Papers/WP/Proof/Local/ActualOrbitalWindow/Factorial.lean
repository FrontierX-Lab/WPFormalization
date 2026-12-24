import Papers.WP.Proof.Local.ActualOrbitalWindow.Piece

/-! SAME true actual piece, before all functions, under original edge
ordering. The new consumer is FullFilling AH, never a renamed tuple fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.OrbitalWindow
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.WindowRecords
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
attribute [local instance] windowDiscrete windowFree
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (q:StarRecord B hc l beta)
/-- The actual EDGE-order multiplicity of AH is exactly r!, distinct
from k! physical-slot labelling and full orbifold stabilizer index. -/
theorem actual_record_orbital_edge_factorial (W:ℝ)
    (hShort:q.catalogue⊆B.curves.short W) (f:ℝ→ℝ) (T:ℝ) :
    (∑'s:RecordWindows B hc l beta q W,(let P:=piece B hc l beta s.val (windowRootOverRecord B hc l beta q s.val s.property)
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=
      (q.catalogue.card.factorial:ℝ)*(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  rw [tsum_fintype]
  simp_rw [actual_window_orbital_over_record B hc l beta q _ _ f T]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.card_eq_fintype_card,actual_record_windows_card B hc l beta q W hShort]

universe u0 v0 w0
open WP.External WP.V5.Local.WPSource

/-- SAME physical 2T window with NO shortness/budget premise. Zero AH terms
are zero on both sides; actual nonsimple support supplies the 2T catalogue
for nonzero terms. All nu, signed arbitrary f, realT and k0 remain included. -/
theorem universal_actual_record_orbital_edge_factorial
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
    {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (h:DeckRegularity B.surface) (f:ℝ→ℝ) (T:ℝ) :
    (∑'s:RecordWindows B hc l beta q (2*T),(let P:=piece B hc l beta s.val (windowRootOverRecord B hc l beta q s.val s.property)
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=
      (q.catalogue.card.factorial:ℝ)*(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  by_cases hn:(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=0
  · simp_rw [actual_window_orbital_over_record B hc l beta q _ _ f T,hn]
    simp
  · obtain ⟨_SP,hSP⟩:=WP.V5.FillingCarrierRecord.exists_actual_orbital_carrier_record W0 B hc h l beta
    exact actual_record_orbital_edge_factorial B hc l beta q (2*T) (hSP q f T hn).2 f T

end WP.V5.OrbitalWindow
