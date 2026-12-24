import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Spatial
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The exact fixed-surface unfolding (W.2) on the original WP source.
The construction fixes all complete carrier cores before the frame integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.SignedRecords
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.V5.CutFullSupport
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.CarrierIntegrability WP.V5.Local.FixedTuple
open WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive WP.V5.RawFibre
open WP.V5.BoundedCodes WP.V5.ActualSignedFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)

/-- Equation (W.2) for every original complete source surface and every
bounded Borel positive-order window test. The right side uses the original
full-support frame integral of each canonical native complete carrier.
The source's cusp labels are supplied by its actual labeled WP source. -/
theorem original_source_window_carrier_unfolding_w2 (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j)
    (f : BorelWindowTest R j) :
    let B := A.model g n X
    let c := hc g n X
    let h := SB.regularity g n hs X
    let l := chosenSourceLift B.surface
    let SP := originalSupportingPieces B c l
    let beta := sourceCuspEquiv W0 g n hs X
    let fibre (Y : CarrierImage B c SP) :=
      signedFibre (starGroup B c l beta h (carrierRecord B c l beta SP Y)) R j (extendWindowTest f.val)
    Summable fibre ∧
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B c h SP j)
      (nonannularPrimitiveTupleSubset_invariant B c h SP j) (extendWindowTest f.val) fr
        ∂frameMeasure (sourceGroup B.surface h)) =
      ∑' Y : CarrierImage B c SP, fibre Y := by
  dsimp only
  let B := A.model g n X
  let c := hc g n X
  let h := SB.regularity g n hs X
  let l := chosenSourceLift B.surface
  let SP := originalSupportingPieces B c l
  let beta := sourceCuspEquiv W0 g n hs X
  obtain ⟨K,hK,hTest⟩ := f.property.2
  let fibre (Y : CarrierImage B c SP) :=
    signedFibre (starGroup B c l beta h (carrierRecord B c l beta SP Y)) R j (extendWindowTest f.val)
  have hFibre : fibre = fun Y => physicalSignedCarrierFibre B c h SP R j (extendWindowTest f.val) Y :=
    funext (native_carrier_signed_eq_physical B c h l beta SP R hR j f.val f.property.1 K hK hTest)
  change Summable fibre ∧ _ = ∑' Y, fibre Y
  rw [hFibre]
  exact original_signed_physical_carrier_assembly B c h l beta SP R hR j f.val f.property.1 K hK hTest

/-- W.2 on the same original WP point, with the complete support and all
of its physical rooted records produced before the frame integrals. -/
theorem original_source_window_carrier_unfolding_w2_with_carrier_records (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : BorelWindowTest R j) :
    let B := A.model g n X
    let c := hc g n X
    let h := SB.regularity g n hs X
    let l := chosenWPLift W0 g n hs X
    let beta := sourceCuspEquivAtWPLift W0 g n hs X
    ∃ SP : SupportingPieceClassics B c,
    ∃ q : ∀ Y : CarrierImage B c SP, StarRecord B c l beta,
      (∀ Y, let Q := recordPiece B c l (q Y).catalogue (q Y).simple (q Y).disjoint beta (q Y).root
        Q.point '' intrinsicInterior Q.model = Y.val) ∧
      let fibre (Y : CarrierImage B c SP) :=
        signedFibre (starGroup B c l beta h (q Y)) R j (extendWindowTest f.val)
      Summable fibre ∧
        (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
          (nonannularPrimitiveTupleSubset B c h SP j)
          (nonannularPrimitiveTupleSubset_invariant B c h SP j) (extendWindowTest f.val) fr
            ∂frameMeasure (sourceGroup B.surface h)) =
          ∑' Y : CarrierImage B c SP, fibre Y := by
  intro B c h l beta
  let SP := originalSupportingPieces B c l
  refine ⟨SP, carrierRecord B c l beta SP, fun Y => carrier_record_image_eq B c l beta SP Y, ?_⟩
  exact original_source_window_carrier_unfolding_w2 W0 g n hs X R hR j hj f

end WP.V5.SignedRecords
