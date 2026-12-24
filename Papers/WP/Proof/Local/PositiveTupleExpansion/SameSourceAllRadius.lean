import Papers.WP.Proof.Local.PositiveTupleExpansion.AllRadius
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.BasedCarrier
open WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral WP.V5.Local.CarrierIntegrability
open WP.V5.Local.CarrierPartition WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.SupportConjugation WP.V5.Local.FilledComponent WP.V5.Local.FN
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift WP.External

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- The corrected source (W.6), on EVERY point of the SAME original moduli
family. The cusp multiplicity comes from W0's actual complete labelled ends;
no probability limit, expected-count formula, area-bound or extra normal
sampling interface is assumed. The supporting-piece premise is the existing
upstream same-source qualitative geometry, not the desired tuple identity. -/
theorem same_source_all_radius_exact_tuple_expansion (Bwp : SourceBundle A hcomplete)
    (W0 : ClassicalWPSource Bwp) (g n : ℕ) (hst : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0))
    (SP : SupportingPieceClassics (A.model g n X) (hcomplete g n X)) :
    let B:=A.model g n X
    let hc:=hcomplete g n X
    let h:=Bwp.regularity g n hst X
    ∃ (W : CarrierImage B hc SP→Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP,WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP,SupportCluster B hc h (W Y) (D Y)),
      (∀ Y,Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ R : ℝ,∀ j : ℕ,0<j→∀ f : WindowTuple R j→ℝ,Measurable f→
      ∀ C : ℝ,(∀ a,|f a|≤C)→
      Summable (fun gamma : SimpleCurve B=>hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j (extendWindowTest f)) ∧
      Summable (fun Y=>carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j (extendWindowTest f)) ∧
      (∫ fr : FrameBundle (sourceGroup B.surface h),
        ∑ t : OrderedTuple (frameConfiguration (sourceGroup B.surface h) R fr).atoms j,
          f (orderedTupleInWindow (sourceGroup B.surface h) R fr j t)
        ∂frameMeasure (sourceGroup B.surface h))=
      (n:ℝ)*parabolicSignedFibre R j (extendWindowTest f)+
      (∑' gamma : SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j (extendWindowTest f))+
      ∑' Y,carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j (extendWindowTest f) := by
  dsimp only
  let _ : DiscreteTopology (sourceDeck (A.model g n X).surface):=(Bwp.regularity g n hst X).discrete
  let l : SL2Lift (sourceDeck (A.model g n X).surface):=
    classicalLift _ (sourceGroup (A.model g n X).surface (Bwp.regularity g n hst X)).property.2
  exact exists_positive_all_radius_three_support_expansion (A.model g n X) (hcomplete g n X)
    (Bwp.regularity g n hst X) SP l ((W0.typeData g n hst).sourceCusps X).peripheral

end WP.V5.Stage1.CyclicModels
