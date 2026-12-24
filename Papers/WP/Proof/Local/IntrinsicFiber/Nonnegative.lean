import Papers.WP.Proof.Local.IntrinsicFiber.ClassicalTubeArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise BigOperators
namespace WP.V5.Local.IntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FixedTuple
open WP.V5.Local.FiberLocalization WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- Actual intrinsic rooted-fiber bound, conditional ONLY on explicitly
registered ordinary funnel geometry in ClassicalTubeArea. All own support,
confinement, count, frame-area and integral steps are proved. ONE M_R is fixed
before every actual core/group/formal boundary system/order/full-frame test.
The complete quotient may have infinite area; no own bound is a source field. -/
theorem uniform_native_intrinsic_fiber_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
      (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
      (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
        (Ico 0 (Classes.length Delta c)))
      (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
      (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F),
      let S := finiteCutQuotientSurface Delta hf F hs hd z hz
      ∀ (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
        (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group)
        (k : ℕ) (beta : BoundarySystem Gamma k)
        (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (C : ℝ≥0∞), (∀ a, f a≤C) →
      (∫⁻ fr, quotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
        (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f fr ∂frameMeasure Gamma)≤
        (M : ℝ≥0∞)^j*C*(S.area univ+ENNReal.ofReal ((∑ i : Fin k, beta.lengths i)*Real.sinh (R/2))) := by
  obtain ⟨M,hM⟩ := uniform_native_neighborhood_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Delta hDisc hFree hf F hs hd z hz
  dsimp only
  intro h hCore Gamma hGroup k beta j f C hfC
  have hBound := hM Delta hf F hs hd z hz h hCore Gamma hGroup j f C hfC
  rw [Classical.native_core_neighborhood_area Delta hf F hs hd z hz Gamma hGroup hCore beta (R/2)
    (div_nonneg hR (by norm_num))] at hBound
  exact hBound

end WP.V5.Local.IntrinsicFiber
