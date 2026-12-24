import Papers.WP.Proof.Local.UniversalCyclicModels.WholeUniversal
import Papers.WP.Proof.Local.TupleIntegral.SourceWindowIdentity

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

/-- The signed positive/negative representation is exactly the ORIGINAL
finite ordered-window sum, for all orders (including canonical order0). -/
theorem signed_univ_eq_original_window (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (f : WindowTuple R j→ℝ) (fr : FrameBundle Gamma) :
    signedQuotientTupleSum Gamma R j univ (univTupleSubset_invariant _ j) (extendWindowTest f) fr=
      ∑ t : OrderedTuple (frameConfiguration Gamma R fr).atoms j,f (orderedTupleInWindow Gamma R fr j t) := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change signedQuotientTupleSum Gamma R j univ (univTupleSubset_invariant _ j) (extendWindowTest f)
      (frameProjection Gamma x)=_
    rw [signedQuotientTupleSum_projection]
    simp only [Set.mem_univ,ite_true]
    apply Finset.sum_congr rfl
    intro t _ht
    exact extendWindowTest_orderedTuple f Gamma (frameProjection Gamma x) t

/-- Corrected source W.6 deterministic window-testing identity: arbitrary
bounded Borel f on K_R^j, actual cusp multiplicity n, original UNORIENTED
simple waists, and full physical-support actual carrier fibres. No universal
fibre bound, WP integration, or admissible carrier-type cutoff is claimed. -/
theorem exists_positive_window_three_support_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    ∃ (W : CarrierImage B hc SP→Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP,WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP,SupportCluster B hc h (W Y) (D Y)),
      (∀ Y,Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ R : ℝ,0≤R→∀ j : ℕ,0<j→∀ f : WindowTuple R j→ℝ,Measurable f→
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
  obtain ⟨W,D,s,hY,hFormula⟩:=exists_positive_three_support_universal_expansion B hc h SP l P
  refine ⟨W,D,s,hY,?_⟩
  intro R hR j hj f hf C hC
  have hb : ∀ a,|extendWindowTest f a| ≤ max C 0 := by
    intro a
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f (max C 0)
      (le_max_right C 0) (fun t=>(show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans
        (le_max_left C 0)) a
  simpa only [signed_univ_eq_original_window] using
    hFormula R hR j hj (extendWindowTest f) (measurable_extendWindowTest f hf) (max C 0) hb

end WP.V5.Stage1.CyclicModels
