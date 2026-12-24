import Papers.WP.Proof.Local.ActualSignedFibre.Frame
import Papers.WP.Proof.Local.IntrinsicFiber.AbsoluteValue

/-! Actual finite-geodesic-cut consumer. The absolute-integral estimate and
integrability are PRODUCED by the existing true intrinsic bound, with one M_R
before every native core, true formal boundary system, order and test. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualSignedFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordLines
open WP.V5.Local.JointSupport WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.Local.TupleIntegral
open WP.V5.Local.CoreMarking WP.V5.Local.CarrierIntegrability WP.V5.Local.IntrinsicFiber
open WP.V5.ActualSupportFunctor WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The literal source PSL core group of the actual native finite cut.
The nonempty-interior witness is proved from the actual cut point. -/
def nativeCore (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F, ∀ d∈F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : UpperHalfPlane) (hz : z∈cutOpen Delta F)
    (h : DeckRegularity (finiteCutQuotientSurface Delta hf F hs hd z hz))
    (hCore : (finiteCutQuotientSurface Delta hf F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz))) : CoreGroup :=
  sourceCoreGroup (finiteCutQuotientSurface Delta hf F hs hd z hz) h hCore
    (by exact pieceDomain_interior_nonempty Delta F z hz)

/-- The actual absolute fibre is finite, the actual signed observable is
integrable, the original signed frame integral equals its ACTUAL NN parts,
and the correct area/perimeter envelope holds. No own bound is a premise. -/
theorem uniform_native_signed_fibre (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
      (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
      (hs : ∀ c∈F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
        (Ico 0 (Classes.length Delta c)))
      (hd : ∀ c∈F, ∀ d∈F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
      (z : UpperHalfPlane) (hz : z∈cutOpen Delta F),
      let S:=finiteCutQuotientSurface Delta hf F hs hd z hz
      ∀ (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
        (k : ℕ) (beta : BoundarySystem (sourceGroup S h) k)
        (j : ℕ) (f : (Fin j → PSL2) → ℝ), Measurable f → ∀ C : ℝ, (∀ a, |f a|≤C) →
      let Gamma:=nativeCore Delta hf F hs hd z hz h hCore
      actualFibre R j (fun a => ENNReal.ofReal |f a|) Gamma≠⊤ ∧
      Integrable (signedFrameValue Gamma R j f) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R j f=
        (actualFibre R j (fun a => ENNReal.ofReal (f a)) Gamma).toReal-
        (actualFibre R j (fun a => ENNReal.ofReal (-f a)) Gamma).toReal ∧
      |signedFibre Gamma R j f|≤
        (M : ℝ)^j*C*((S.area univ).toReal+(∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_native_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Delta hDisc hFree hf F hs hd z hz
  let S:=finiteCutQuotientSurface Delta hf F hs hd z hz
  dsimp only
  intro h hCore k beta j f hfMeas C hfC
  let hi : (interior S.domain).Nonempty := pieceDomain_interior_nonempty Delta F z hz
  let Gamma:=nativeCore Delta hf F hs hd z hz h hCore
  have hC0 : 0≤C := (abs_nonneg (f (fun _ => 1))).trans (hfC (fun _ => 1))
  have hL : 0≤(∑ i : Fin k, beta.lengths i)*Real.sinh (R/2) :=
    mul_nonneg (Finset.sum_nonneg (fun i _ => (beta.lengths_pos i).le))
      (Real.sinh_nonneg_iff.mpr (div_nonneg hR (by norm_num)))
  let K : ℝ≥0∞ := (M : ℝ≥0∞)^j*ENNReal.ofReal C*
    (S.area univ+ENNReal.ofReal ((∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)))
  have hK : K≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨S.finite_area,ENNReal.ofReal_ne_top⟩)
  have hb := hM Delta hf F hs hd z hz h hCore (sourceGroup S h) rfl k beta j
    (fun a => ENNReal.ofReal |f a|) (ENNReal.ofReal C)
    (fun a => ENNReal.ofReal_le_ofReal (hfC a))
  have hAbs := ne_top_of_le_ne_top hK hb
  have hp := signed_integral_parts (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
    (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f hfMeas (frameMeasure (sourceGroup S h)) hAbs
  have hnn (g : (Fin j → PSL2) → ℝ≥0∞) (hg : Measurable g) :
      actualFibre R j g Gamma=∫⁻ fr, quotientTupleSum (sourceGroup S h) R j
        (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) g fr ∂frameMeasure (sourceGroup S h) :=
    supportCoordinateFibre_eq_source_quotient_fibre S h hCore hi R j g hg
  have hpoint : signedFrameValue Gamma R j f=
      signedQuotientTupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f :=
    funext (signedFrameValue_eq_source S h hCore hi R j f)
  have hsrc : signedFibre Gamma R j f=
      ∫ fr, signedQuotientTupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f fr ∂frameMeasure (sourceGroup S h) :=
    signedFibre_eq_source_integral S h hCore hi R j f
  refine ⟨?_,?_,?_,?_⟩
  · rw [hnn _ hfMeas.abs.ennreal_ofReal]
    exact hAbs
  · rw [hpoint]
    exact hp.1
  · change signedFibre Gamma R j f =
      (actualFibre R j (fun a => ENNReal.ofReal (f a)) Gamma).toReal-
      (actualFibre R j (fun a => ENNReal.ofReal (-f a)) Gamma).toReal
    rw [hsrc,hp.2,hnn (fun a => ENNReal.ofReal (f a)) hfMeas.ennreal_ofReal,
      hnn (fun a => ENNReal.ofReal (-f a)) hfMeas.neg.ennreal_ofReal]
  · have hn := signed_tuple_integral_le_of_absolute_bound (sourceGroup S h) R j
      (relativeCoreSubset S (sourceGroup S h) j)
      (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f hfMeas
      (frameMeasure (sourceGroup S h)) K hK hb
    rw [←hsrc] at hn
    simpa only [K,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hC0,ENNReal.toReal_add S.finite_area ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL] using hn

/-- The same produced native bound for EVERY source bounded Borel test on
K_R^j itself. The existing zero extension preserves its values on all actual
tuples and needs no global extension selected in the hypotheses. -/
theorem uniform_native_window_signed_fibre (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
      (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
      (hs : ∀ c∈F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
        (Ico 0 (Classes.length Delta c)))
      (hd : ∀ c∈F, ∀ d∈F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
      (z : UpperHalfPlane) (hz : z∈cutOpen Delta F),
      let S:=finiteCutQuotientSurface Delta hf F hs hd z hz
      ∀ (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
        (k : ℕ) (beta : BoundarySystem (sourceGroup S h) k)
        (j : ℕ) (f : WindowTuple R j → ℝ), Measurable f →
      ∀ C : ℝ, 0≤C → (∀ a, |f a|≤C) →
      let Gamma:=nativeCore Delta hf F hs hd z hz h hCore
      actualFibre R j (fun a => ENNReal.ofReal |extendWindowTest f a|) Gamma≠⊤ ∧
      Integrable (signedFrameValue Gamma R j (extendWindowTest f)) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R j (extendWindowTest f)=
        (actualFibre R j (fun a => ENNReal.ofReal (extendWindowTest f a)) Gamma).toReal-
        (actualFibre R j (fun a => ENNReal.ofReal (-extendWindowTest f a)) Gamma).toReal ∧
      |signedFibre Gamma R j (extendWindowTest f)|≤
        (M : ℝ)^j*C*((S.area univ).toReal+(∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_native_signed_fibre R hR
  refine ⟨M,?_⟩
  intro Delta hDisc hFree hf F hs hd z hz
  dsimp only
  intro h hCore k beta j f hfMeas C hC hfC
  exact hM Delta hf F hs hd z hz h hCore k beta j (extendWindowTest f)
    (measurable_extendWindowTest f hfMeas) C (fun a => by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
        (fun t => by simpa only [Real.norm_eq_abs] using hfC t) a)
end WP.V5.ActualSignedFibre
