import Papers.WP.Proof.Local.UniversalCyclicModels.ModelFibres
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Positive-order SIGNED deterministic three-support expansion, with all
three terms genuinely unfolded into their SAME-source complete subgroup
covers. Cyclic orientations are internal, original simple curves are
unoriented, and the actual cusp labels are complete and distinct. Universal cyclic models have the literal standard PSL generators. WP-moduli integration remains separate. -/
theorem exists_positive_three_support_universal_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (D Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ), 0<j → ∀ (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ C : ℝ, (∀ a, |f a|≤C) →
      Summable (fun gamma : SimpleCurve B => hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j f) ∧
      Summable (fun Y => carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f) ∧
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j univ
        (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ((n:ℝ)*parabolicSignedFibre R j f)+
      (∑' gamma : SimpleCurve B, hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j f)+
      ∑' Y, carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f := by
  obtain ⟨W,D,s,hY,hFormula⟩:=exists_positive_three_support_signed_cover_expansion B hc h SP l P
  refine ⟨W,D,s,hY,?_⟩
  intro R hR j hj f hf C hC
  obtain ⟨hSimple,hCarrier,hFormula⟩:=hFormula R hR j hj f hf C hC
  have hCusp : ∀ i : Fin n,cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j f=
      parabolicSignedFibre R j f := by
    intro i
    apply parabolic_cover_signedFibre _ _ (fun he=>(P.primitive i).1 (Subtype.ext he)) _ R j f hf
    obtain ⟨A,hA,hpar⟩:=P.parabolic i
    exact ⟨A,hA,matrix_parabolic_abs_trace A hpar⟩
  have hWaist : ∀ gamma : SimpleCurve B,
      cyclicSignedFrameFibre (sourceGroup B.surface h) (sourceCurveAxis B.surface B.curves h gamma.val).deck R j f=
        hyperbolicSignedFibre (B.curves.length gamma.val) (B.curves.representative gamma.val).period_pos R j f := by
    intro gamma
    exact hyperbolic_cover_signedFibre _ (sourceCurveAxis B.surface B.curves h gamma.val) R j f hf
  refine ⟨hSimple.congr hWaist,hCarrier,?_⟩
  rw [hFormula]
  have hp : (∑ i : Fin n,cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j f)=
      (n:ℝ)*parabolicSignedFibre R j f := by simp_rw [hCusp];simp
  rw [hp,tsum_congr hWaist]

end WP.V5.Stage1.CyclicModels
