import Papers.WP.Proof.Local.RecordTwoRootUnfolding.Subgroup
import Papers.WP.Proof.Local.TwoRootUnfold.Product

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.RecordProduct
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.TupleIntegral WP.V5.Local.CosetUnfolding WP.V5.Stage1.CoherentLift
open WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- BOTH literal original ambient coset sums unfold into the SAME
preassigned actual record frame measure. The group dictionary is supplied
by its OWN proof; neither Haar/product/area normalization is a new field. -/
theorem actual_record_two_root_coset_unfolding (FH : FixedFrameHaarGeometry)
    (Y : CarrierImage B hc SP)
    (F : FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val ×
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val→ℝ≥0∞)
    (hF : Measurable F) :
    let Gamma:=sourceGroup B.surface h
    let H:=recordSubgroup B hc h l beta SP Y
    let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val
    (∫⁻x in frameFundamentalSet Gamma,∫⁻y in frameFundamentalSet Gamma,
      ∑'q : Deck Gamma⧸H,∑'r : Deck Gamma⧸H,
        F (frameProjection K ((q.out : PSL2)⁻¹*x),frameProjection K ((r.out : PSL2)⁻¹*y))
          ∂modelFrameHaar ∂modelFrameHaar)=
      ∫⁻fr,∫⁻fr',F (fr,fr') ∂frameMeasure K ∂frameMeasure K :=by
  let Gamma:=sourceGroup B.surface h
  let H:=recordSubgroup B hc h l beta SP Y
  have transport (K : SurfaceGroup) (hK : subgroupSurface Gamma H=K)
      (F : FrameBundle K×FrameBundle K→ℝ≥0∞) (hF : Measurable F) :
      (∫⁻x in frameFundamentalSet Gamma,∫⁻y in frameFundamentalSet Gamma,
        ∑'q : Deck Gamma⧸H,∑'r : Deck Gamma⧸H,
          F (frameProjection K ((q.out : PSL2)⁻¹*x),frameProjection K ((r.out : PSL2)⁻¹*y))
            ∂modelFrameHaar ∂modelFrameHaar)=
        ∫⁻fr,∫⁻fr',F (fr,fr') ∂frameMeasure K ∂frameMeasure K:=by
    subst K
    exact TwoRootUnfold.actual_two_root_quotient_frame_coset_unfolding FH Gamma H F hF
  exact transport _ (recordSubgroup_surface B hc h l beta SP Y) F hF

end WP.V5.Stage1.RecordProduct
