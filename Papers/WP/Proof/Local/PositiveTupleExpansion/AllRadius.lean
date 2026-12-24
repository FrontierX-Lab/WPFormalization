import Papers.WP.Proof.Local.PositiveTupleExpansion.NegativeRadius

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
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

/-- Full real-radius scope of the corrected positive-order deterministic
window equation. Negative radii are handled by true empty-window geometry,
while order0 remains separate; no source quantifier is weakened. -/
theorem exists_positive_all_radius_three_support_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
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
  obtain ⟨W,D,s,hY,hFormula⟩:=exists_positive_window_three_support_expansion B hc h SP l P
  refine ⟨W,D,s,hY,?_⟩
  intro R j hj f hf C hC
  by_cases hR : 0≤R
  · exact hFormula R hR j hj f hf C hC
  · have hn : R<0:=lt_of_not_ge hR
    have hSimple : ∀ gamma : SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j (extendWindowTest f)=0 := by
      intro gamma
      unfold hyperbolicSignedFibre
      simp_rw [negative_window_signed_sum _ R hn j hj]
      exact integral_zero _ _
    have hCarrier : ∀ Y,carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j (extendWindowTest f)=0 := by
      intro Y
      unfold carrierFrameIntegral
      simp_rw [negative_window_signed_sum _ R hn j hj]
      exact integral_zero _ _
    have hPar : parabolicSignedFibre R j (extendWindowTest f)=0 := by
      unfold parabolicSignedFibre
      simp_rw [negative_window_signed_sum _ R hn j hj]
      exact integral_zero _ _
    have hSource : (∫ fr : FrameBundle (sourceGroup B.surface h),
        ∑ t : OrderedTuple (frameConfiguration (sourceGroup B.surface h) R fr).atoms j,
          f (orderedTupleInWindow (sourceGroup B.surface h) R fr j t)
        ∂frameMeasure (sourceGroup B.surface h))=0 := by
      simp_rw [←signed_univ_eq_original_window,negative_window_signed_sum _ R hn j hj]
      exact integral_zero _ _
    simp_rw [hSimple,hCarrier]
    simp only [summable_zero,tsum_zero,hPar,hSource,mul_zero,add_zero,and_self]

end WP.V5.Stage1.CyclicModels
