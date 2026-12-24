import Papers.WP.Proof.Local.PositiveTupleExpansion.Window
import Papers.WP.Proof.Local.OuterSignedCarrierWP.Signed
import Papers.WP.Proof.Local.UniversalCyclicModels.WholeUniversal
import Papers.WP.Proof.Local.AnnularFibreBounds.Window

/-! The exact literal three-term source identity, with the nonannular
term written as the original source integral rather than a chosen carrier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.FN WP.V5.Local.CarrierPartition WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

/-- Exact same-source signed tuple identity, with its literal original
nonannular event. Covers are not assumed finite-area. -/
theorem actual_three_term_frame_identity
 (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(P:PeripheralSystem (sourceGroup B.surface h) n)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
 (C:ℝ)(hC:∀t,|f t|≤C):
 (∫fr:FrameBundle (sourceGroup B.surface h),
   ∑t:OrderedTuple (frameConfiguration (sourceGroup B.surface h) R fr).atoms j,
    f (orderedTupleInWindow (sourceGroup B.surface h) R fr j t)
   ∂frameMeasure (sourceGroup B.surface h))=
 (n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f+
  (∑'gamma:SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
   (B.curves.representative gamma.val).period_pos R j (extendWindowTest f))+
  WP.V5.OuterSigned.sourceSigned B hc h R j (extendWindowTest f):=by
 let _ : IsFiniteMeasure (frameMeasure (sourceGroup B.surface h)):=source_frame_finite B.surface hc h l
 let SP:=originalSupportingPieces B hc l
 have hb:∀a,|extendWindowTest f a|≤ max C 0:=by
  intro a
  simpa only [Real.norm_eq_abs] using extendWindowTest_bound f (max C 0) (le_max_right C 0)
   (fun t=>(show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left C 0)) a
 have hm:=measurable_extendWindowTest f hf
 have he:=signed_frame_three_support_partition B hc h SP l R hR j hj (extendWindowTest f) hm (max C 0) hb
 have hpar:=parabolic_signed_cyclic_cover_expansion B h P R hR j hj (extendWindowTest f) hm (max C 0) hb
 obtain ⟨_hsumm,hsimple⟩:=simple_signed_cyclic_cover_expansion B hc h R hR j hj (extendWindowTest f) hm (max C 0) hb
 have hp(i:Fin n):cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j (extendWindowTest f)=
  parabolicSignedFibre R j (extendWindowTest f):=by
   apply parabolic_cover_signedFibre _ _ (fun he=>(P.primitive i).1 (Subtype.ext he)) _ R j (extendWindowTest f) hm
   obtain ⟨A,hA,hPA⟩:=P.parabolic i
   exact ⟨A,hA,matrix_parabolic_abs_trace A hPA⟩
 have hs(gamma:SimpleCurve B):cyclicSignedFrameFibre (sourceGroup B.surface h)
   (sourceCurveAxis B.surface B.curves h gamma.val).deck R j (extendWindowTest f)=
   hyperbolicSignedFibre (B.curves.length gamma.val) (B.curves.representative gamma.val).period_pos R j (extendWindowTest f):=
    hyperbolic_cover_signedFibre _ (sourceCurveAxis B.surface B.curves h gamma.val) R j (extendWindowTest f) hm
 have hnon:WP.V5.OuterSigned.sourceSigned B hc h R j (extendWindowTest f)=
  ∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
   (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h):=by
   have hz:=WP.V5.OuterSigned.nonannularEvent_eq_physical B hc h SP j hj
   simp only [WP.V5.OuterSigned.sourceSigned,hz]
 have hp2:(∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
   (parabolicTupleSubset_invariant B h j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h))=
   (n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f:=by
    calc
     _=∑i:Fin n,cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j (extendWindowTest f):=hpar
     _=_:=by simp_rw [hp];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,WP.V5.Stage1.AnnularBound.parabolicWindowFibre]
 have hs2:(∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
   (simpleCyclicTupleSubset_invariant B hc h j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h))=
   ∑'gamma:SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
    (B.curves.representative gamma.val).period_pos R j (extendWindowTest f):=by
     exact hsimple.trans (tsum_congr hs)
 calc
  _=(∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j univ
    (univTupleSubset_invariant _ j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h)):=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun fr=>(signed_univ_eq_original_window (sourceGroup B.surface h) R j f fr).symm)
  _=_:=he.trans (congrArg₂ (fun x y:ℝ=>x+y) (congrArg₂ (fun x y:ℝ=>x+y) hp2 hs2) hnon.symm)

end WP.V5.FiniteMean
