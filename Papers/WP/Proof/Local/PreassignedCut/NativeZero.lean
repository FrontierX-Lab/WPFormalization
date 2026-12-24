import Papers.WP.Proof.Local.PreassignedCut.Budget
import Papers.WP.Proof.Local.ActualSignedFibre.Frame
import Papers.WP.Proof.Local.FunnelConfinement.Frame

/-! Literal zero terms, before any integration, on the SAME true native
factory. No finite measure is assumed on the complete native frame cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.Local.CarrierIntegrability
open WP.V5.Local.JointSupport WP.V5.Local.FunnelConfinement WP.V5.SupportCreator
open WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance nativeZeroDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance nativeZeroFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z∈cutOpen l.group F)
local notation "S" => finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz
variable (hS : DeckRegularity (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz))
  (hCore : (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz).domain=
    CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz)))
  (R0 : ℝ) (hR : 0≤R0) (j : ℕ)
  (hNo : ¬BoundedSupportImage B hc h l R0 j (sourceImage B hc l F z))
local notation "hi" => pieceDomain_interior_nonempty l.group F z hz
local notation "Gamma" => sourceCoreGroup S hS hCore hi
include h hS hCore hR hNo

/-- Fullness and the actual window already force the proved ambient budget. -/
theorem native_full_window_impossible
    (q : PrimitiveDeckTuple (sourceGroup S hS) j)
    (hq : q∈relativeCoreSubset S (sourceGroup S hS) j)
    (x : PSL2) (hx : x∈windowFrames (sourceGroup S hS) R0 j q) : False := by
  apply hNo
  apply source_full_bounded_image B hc l F hs hd z hz h hS hCore
    (fun i=>(q.val i:PSL2)) (fun i=>(q.val i).property) hq (x • UpperHalfPlane.I) R0 hR
  intro i
  rw [displacement_frame_basepoint]
  exact hx i

theorem native_tupleSum_zero (f : (Fin j→PSL2)→ℝ≥0∞) (x : PSL2) :
    tupleSum (sourceGroup S hS) R0 j (relativeCoreSubset S (sourceGroup S hS) j) f x=0 := by
  unfold tupleSum
  apply ENNReal.tsum_eq_zero.mpr
  intro q
  by_cases hq : q∈relativeCoreSubset S (sourceGroup S hS) j
  · by_cases hx : x∈windowFrames (sourceGroup S hS) R0 j q
    · exact (native_full_window_impossible B hc h l F hs hd z hz hS hCore R0 hR j hNo q hq x hx).elim
    · simp only [hq,ite_true,Set.indicator_of_notMem hx]
  · simp only [hq,ite_false]

theorem native_quotientTupleSum_zero (f : (Fin j→PSL2)→ℝ≥0∞)
    (fr : FrameBundle (sourceGroup S hS)) :
    quotientTupleSum (sourceGroup S hS) R0 j (relativeCoreSubset S (sourceGroup S hS) j)
      (relativeCoreSubset_invariant S hS hCore (sourceGroup S hS) rfl j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x => exact native_tupleSum_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo f x

/-- The nonnegative actual fibre vanishes at its original unnormalized law. -/
theorem native_actualFibre_zero (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    actualFibre R0 j f Gamma=0 := by
  rw [show actualFibre R0 j f Gamma=_ from
    supportCoordinateFibre_eq_source_quotient_fibre S hS hCore hi R0 j f hf]
  simp_rw [native_quotientTupleSum_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo f]
  exact lintegral_zero

/-- Both actual NN parts are zero pointwise; signed absolute integrability
is genuine even when the COMPLETE cover's total frame mass is infinite. -/
theorem native_signedFrameValue_zero (f : (Fin j→PSL2)→ℝ)
    (fr : FrameBundle (Gamma).val) : signedFrameValue Gamma R0 j f fr=0 := by
  rw [signedFrameValue_eq_source S hS hCore hi]
  unfold signedQuotientTupleSum
  rw [native_quotientTupleSum_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo,
    native_quotientTupleSum_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo]
  simp

theorem native_signed_zero_integrable (f : (Fin j→PSL2)→ℝ) :
    Integrable (signedFrameValue Gamma R0 j f) (frameMeasure (Gamma).val) ∧
    signedFibre Gamma R0 j f=0 := by
  have he : signedFrameValue Gamma R0 j f=fun _=>0 :=
    funext (native_signedFrameValue_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo f)
  constructor
  · rw [he]
    exact integrable_zero _ _ _
  · unfold signedFibre
    rw [he,integral_zero]
end WP.V5.PreassignedCut
