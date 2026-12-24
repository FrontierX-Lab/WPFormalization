import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Activity
import Papers.WP.Proof.Local.PairCutCover.Data
import Papers.WP.Proof.Local.ActualFillingCarrierRecord.Source

/-! Actual orbital activity supplies the short union catalogue and the
individual two-root caps. The original disjoint carriers themselves
construct the common cut and the two actual values before ALL tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.DisjointCarriers
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance eligibleMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance eligibleMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- ANY genuinely active preassigned record has a true short catalogue.
The existing OWN full-filling inverse supplies this, not a new box premise. -/
theorem nonzero_record_catalogue_short (q:StarRecord B hc l beta)
    (f:ℝ→ℝ) (T:ℝ) (hq:recordWeight B hc l beta q f T≠0):
    q.catalogue⊆B.curves.short (2*T):=by
  obtain ⟨_SP,hSP⟩:=WP.V5.FillingCarrierRecord.exists_actual_orbital_carrier_record W0 B hc h l beta
  exact (hSP q f T hq).2

/-- A truly active disjoint original carrier pair lies in the actual
finite-catalogue two-root source. Every physical seam, individual root cap
and literal AH value is supplied by the SAME constructed common cut.
The ordered roots precede ALL subsequent signed tests. -/
theorem active_disjoint_carrier_pair_eligible
    (P Q:SupportingPieceClassics B hc) (Y:CarrierImage B hc P) (Z:CarrierImage B hc Q)
    (hYZ:Disjoint Y.val Z.val) (f q:ℝ→ℝ) (T:ℝ)
    (hYActive:recordWeight B hc l beta (carrierRecord B hc l beta P Y) f T≠0)
    (hZActive:recordWeight B hc l beta (carrierRecord B hc l beta Q Z) q T≠0):
    let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)
    let kappa:=nativeEdges B hc l F
    let hi:=nativeEdges_injective B hc l F
    let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
    let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
    let D:=cutData B hc l kappa hi hs hd beta
    F⊆B.curves.short (2*T) ∧
    ∃roots:Fin 2→Fin D.components,PairCutCover.Eligible D (JointTopology.eulerCap (4*T)) roots ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta (roots 0)).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta (roots 0)).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta (roots 1)).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta (roots 1)).model ∧
      ∀(f0 q0:ℝ→ℝ)(T0 S0:ℝ),
        (∑alpha∈((pieceAt B hc l kappa hi hs hd beta (roots 0)).model.curves.short T0).filter
          (FullFilling (pieceAt B hc l kappa hi hs hd beta (roots 0)).model
            (pieceAt B hc l kappa hi hs hd beta (roots 0)).boundary),
          primitiveWeight (pieceAt B hc l kappa hi hs hd beta (roots 0)).model f0 T0 alpha)*
        (∑alpha∈((pieceAt B hc l kappa hi hs hd beta (roots 1)).model.curves.short S0).filter
          (FullFilling (pieceAt B hc l kappa hi hs hd beta (roots 1)).model
            (pieceAt B hc l kappa hi hs hd beta (roots 1)).boundary),
          primitiveWeight (pieceAt B hc l kappa hi hs hd beta (roots 1)).model q0 S0 alpha)=
        recordWeight B hc l beta (carrierRecord B hc l beta P Y) f0 T0*
          recordWeight B hc l beta (carrierRecord B hc l beta Q Z) q0 S0:=by
  dsimp only
  have hShortY:=nonzero_record_catalogue_short B hc l beta W0 h _ f T hYActive
  have hShortZ:=nonzero_record_catalogue_short B hc l beta W0 h _ q T hZActive
  refine ⟨Finset.union_subset hShortY hShortZ,?_⟩
  obtain ⟨c,d,hcd,hY,hZ,hCover,hVal⟩:=
    disjoint_carrier_pair_actual_orbital_components B hc l beta W0 h P Q Y Z hYZ
  refine ⟨![c,d],?_,hY,hZ,hVal⟩
  refine ⟨?_,?_,?_⟩
  · intro i j he
    fin_cases i <;>fin_cases j <;>simp_all
  · intro i
    fin_cases i
    · exact nonzero_record_same_image_child_cap B hc l beta W0 h _ f T hYActive
        _ _ _ _ c ((carrier_record_image B hc l beta P Y).trans hY)
    · exact nonzero_record_same_image_child_cap B hc l beta W0 h _ q T hZActive
        _ _ _ _ d ((carrier_record_image B hc l beta Q Z).trans hZ)
  · intro e
    obtain ⟨b,hb|hb⟩:=hCover e
    · exact ⟨b,0,hb⟩
    · exact ⟨b,1,hb⟩

end WP.V5.AHCommonMinimum
