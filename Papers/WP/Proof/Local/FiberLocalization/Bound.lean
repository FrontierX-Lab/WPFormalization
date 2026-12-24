import Papers.WP.Proof.Local.FiberLocalization.Quotient
import Papers.WP.Proof.Local.FixedTuple.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Local.FiberLocalization
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FixedTuple
open WP.V5.Local.FunnelMover WP.V5.Local.FunnelConfinement WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- A single M_R, fixed BEFORE every actual core/group/order/test, bounds
the literal full-support fiber by the ACTUAL quotient core-neighborhood
area. Root localization and frame-area disintegration are proved; no area
or expected-count bound is an extra premise. The separate ordinary funnel
metric-area identity will express this neighborhood area intrinsically. -/
theorem uniform_native_neighborhood_fiber_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
      (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
      (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
        (Ico 0 (Classes.length Delta c)))
      (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
      (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F),
      let S := finiteCutQuotientSurface Delta hf F hs hd z hz
      ∀ (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
        (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group)
        (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (C : ℝ≥0∞), (∀ a, f a≤C) →
      (∫⁻ fr, quotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
        (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f fr ∂frameMeasure Gamma)≤
        (M : ℝ≥0∞)^j*C*area Gamma
          (coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hGroup) (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_tupleSum_bound R hR
  refine ⟨M,?_⟩
  intro Delta hDisc hFree hf F hs hd z hz
  let S := finiteCutQuotientSurface Delta hf F hs hd z hz
  dsimp only
  intro h hCore Gamma hGroup j f C hfC
  let hInv := source_core_invariant S Gamma hGroup
  let E := frameBase Gamma ⁻¹' coreNeighborhood Gamma S.domain hInv (R/2)
  have hE : MeasurableSet E := (measurable_frameBase Gamma)
    (measurableSet_coreNeighborhood Gamma S.domain hInv (R/2))
  have hLe (fr : FrameBundle Gamma) : quotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
      (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f fr≤
        E.indicator (fun _ => (M : ℝ≥0∞)^j*C) fr := by
    by_cases he : fr ∈ E
    · rw [Set.indicator_of_mem he]
      induction fr using Quotient.inductionOn with
      | h x => exact hM Gamma j _ f C hfC x
    · have hZero := native_quotientTupleSum_vanishes_outside Delta hf F hs hd z hz h hCore
        Gamma hGroup R hR j f fr he
      rw [hZero]
      exact zero_le
  calc
    _ ≤ ∫⁻ fr, E.indicator (fun _ => (M : ℝ≥0∞)^j*C) fr ∂frameMeasure Gamma := lintegral_mono hLe
    _ = (M : ℝ≥0∞)^j*C*frameMeasure Gamma E := lintegral_indicator_const hE _
    _ = _ := by rw [frame_neighborhood_measure Gamma S.domain hInv (R/2)]

end WP.V5.Local.FiberLocalization
