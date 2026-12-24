import Papers.WP.Proof.Local.IntrinsicFiber.AbsoluteValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise BigOperators
namespace WP.V5.Local.IntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FixedTuple
open WP.V5.Local.FiberLocalization WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking
open WP.V5.Local.CarrierIntegrability
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The actual bounded REAL Borel-test intrinsic fiber inequality, with the
original core area + total true formal-boundary period*sinh(R/2). All own
steps are proved; the SINGLE new ordinary geometric area source remains
explicitly classical/Root-source-scope-approved. M_R precedes EVERY actual core,
boundary system, order and test. No desired integral bound is a new premise. -/
theorem uniform_native_real_intrinsic_fiber_bound (R : ℝ) (hR : 0≤R) :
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
        (j : ℕ) (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ (C : ℝ), (∀ a, |f a|≤C) →
      |∫ fr, signedQuotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
        (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f fr ∂frameMeasure Gamma|≤
        (M : ℝ)^j*C*((S.area univ).toReal+(∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_native_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Delta hDisc hFree hf F hs hd z hz
  let S := finiteCutQuotientSurface Delta hf F hs hd z hz
  dsimp only
  intro h hCore Gamma hGroup k beta j f hfMeas C hfC
  have hC0 : 0≤C := (abs_nonneg (f (fun _ => 1))).trans (hfC (fun _ => 1))
  have hL : 0≤(∑ i : Fin k, beta.lengths i)*Real.sinh (R/2) :=
    mul_nonneg (Finset.sum_nonneg (fun i _ => (beta.lengths_pos i).le))
      (Real.sinh_nonneg_iff.mpr (div_nonneg hR (by norm_num)))
  let K : ℝ≥0∞ := (M : ℝ≥0∞)^j*ENNReal.ofReal C*
    (S.area univ+ENNReal.ofReal ((∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)))
  have hK : K≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨S.finite_area,ENNReal.ofReal_ne_top⟩)
  have hBound := hM Delta hf F hs hd z hz h hCore Gamma hGroup k beta j
    (fun a => ENNReal.ofReal |f a|) (ENNReal.ofReal C) (fun a => ENNReal.ofReal_le_ofReal (hfC a))
  have hReal := signed_tuple_integral_le_of_absolute_bound Gamma R j (relativeCoreSubset S Gamma j)
    (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f hfMeas (frameMeasure Gamma) K hK hBound
  simpa only [K,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hC0,ENNReal.toReal_add S.finite_area ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hL] using hReal

end WP.V5.Local.IntrinsicFiber
