import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GlobalHyperbolicIsometry

/-! The actual hyperbolic differential expression is invariant under the
full real isometry group, including orientation-reversing coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups _root_.Topology

private def verticalReflection : ℂ →L[ℝ] ℂ :=
  -Complex.conjLIE.toLinearIsometry.toContinuousLinearMap

private theorem verticalReflection_coe (z : ℍ) : verticalReflection (z:ℂ) = (UpperHalfPlane.J • z : ℍ) :=
  (UpperHalfPlane.coe_J_smul z).symm

private theorem verticalReflection_im (z : ℍ) : (UpperHalfPlane.J • z).im = z.im := by
  change ((UpperHalfPlane.J • z : ℍ) : ℂ).im = (z:ℂ).im
  rw [UpperHalfPlane.coe_J_smul, Complex.neg_im, Complex.conj_im, neg_neg]

private theorem laplacian_verticalReflection (F : ℂ → ℂ) (z : ℂ)
    (hF : ContDiffAt ℝ 2 F (verticalReflection z)) :
    Laplacian.laplacian (F ∘ verticalReflection) z = Laplacian.laplacian F (verticalReflection z) := by
  have hJ := (verticalReflection.contDiff (n := 2)).contDiffAt (x := z)
  have hFirst : fderiv ℝ verticalReflection = fun _ => verticalReflection :=
    funext fun _ => verticalReflection.hasFDerivAt.fderiv
  have hSecond : fderiv ℝ (fderiv ℝ verticalReflection) z = 0 := by
    rw [hFirst]
    exact (hasFDerivAt_const verticalReflection z).fderiv
  have hOne : verticalReflection 1 = -1 := by
    change -(starRingEnd ℂ) 1 = -1
    rw [map_one]
  have hI : verticalReflection Complex.I = Complex.I := by
    change -(starRingEnd ℂ) Complex.I = Complex.I
    rw [Complex.conj_I, neg_neg]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [second_fderiv_comp F verticalReflection z 1 1 hF hJ,
    second_fderiv_comp F verticalReflection z Complex.I Complex.I hF hJ,
    hSecond, hFirst, hOne, hI]
  simp only [zero_apply, map_zero, zero_add, map_neg,
    neg_apply, neg_neg]

/-- The complex coordinate representative of a genuine upstairs isometry
on the open upper half-plane. -/
def actualIsometryExpression (E : ℍ ≃ᵢ ℍ) (z : ℂ) : ℂ :=
  (E (UpperHalfPlane.ofComplex z) : ℂ)

theorem actualIsometryExpression_coe (E : ℍ ≃ᵢ ℍ) (z : ℍ) :
    actualIsometryExpression E (z:ℂ) = (E z : ℂ) := by
  rw [actualIsometryExpression, UpperHalfPlane.ofComplex_apply]

private theorem actualIsometryExpression_eventuallyEq (E : ℍ ≃ᵢ ℍ) (z : ℍ) :
    ∃ P : SL(2,ℝ),
      ((∀ w, E w = P • w) ∧ actualIsometryExpression E =ᶠ[𝓝 (z:ℂ)] mobiusExpression P) ∨
      ((∀ w, E w = P • (UpperHalfPlane.J • w)) ∧
        actualIsometryExpression E =ᶠ[𝓝 (z:ℂ)] (mobiusExpression P ∘ verticalReflection)) := by
  obtain ⟨P,hP | hP⟩ := hyperbolic_isometry_eq_SL_or_reflection E E.isometry
  · refine ⟨P,Or.inl ⟨hP,?_⟩⟩
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
    change ∀ᶠ w : ℍ in 𝓝 z, actualIsometryExpression E w = mobiusExpression P w
    exact Eventually.of_forall fun w => by rw [actualIsometryExpression_coe, hP, mobiusExpression_coe]
  · refine ⟨P,Or.inr ⟨hP,?_⟩⟩
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
    change ∀ᶠ w : ℍ in 𝓝 z, actualIsometryExpression E w = (mobiusExpression P ∘ verticalReflection) w
    exact Eventually.of_forall fun w => by
      rw [actualIsometryExpression_coe, hP, Function.comp_apply, verticalReflection_coe, mobiusExpression_coe]

theorem actualIsometryExpression_realAnalytic (E : ℍ ≃ᵢ ℍ) (z : ℍ) :
    AnalyticAt ℝ (actualIsometryExpression E) (z:ℂ) := by
  obtain ⟨P,⟨_,h⟩ | ⟨_,h⟩⟩ := actualIsometryExpression_eventuallyEq E z
  · exact ((mobiusExpression_analytic P z).restrictScalars (𝕜 := ℝ)).congr h.symm
  · have ha : AnalyticAt ℝ (mobiusExpression P) (verticalReflection (z:ℂ)) := by
      rw [verticalReflection_coe]
      exact (mobiusExpression_analytic P (UpperHalfPlane.J • z)).restrictScalars
    exact (ha.comp (verticalReflection.analyticAt _)).congr h.symm

theorem positive_hyperbolic_pullback_isometry (F : ℂ → ℂ) (E : ℍ ≃ᵢ ℍ) (z : ℍ)
    (hF : ContDiffAt ℝ 2 F (E z:ℍ)) :
    -((z.im^2:ℝ):ℂ) * Laplacian.laplacian (F ∘ actualIsometryExpression E) (z:ℂ) =
      -(((E z).im^2:ℝ):ℂ) * Laplacian.laplacian F (E z:ℍ) := by
  obtain ⟨P,⟨hP,h⟩ | ⟨hP,h⟩⟩ := actualIsometryExpression_eventuallyEq E z
  · have he : F ∘ actualIsometryExpression E =ᶠ[𝓝 (z:ℂ)] F ∘ mobiusExpression P :=
      h.fun_comp F
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, hP]
    exact positive_hyperbolic_pullback F P z (by rwa [hP] at hF)
  · have he : F ∘ actualIsometryExpression E =ᶠ[𝓝 (z:ℂ)]
        (F ∘ mobiusExpression P) ∘ verticalReflection := h.fun_comp F
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      laplacian_verticalReflection, verticalReflection_coe, ←verticalReflection_im z, hP]
    · exact positive_hyperbolic_pullback F P (UpperHalfPlane.J • z) (by rwa [hP] at hF)
    · rw [verticalReflection_coe]
      have hm : ContDiffAt ℝ 2 (mobiusExpression P) ((UpperHalfPlane.J • z : ℍ) : ℂ) :=
        (mobiusExpression_analytic P (UpperHalfPlane.J • z)).contDiffAt.restrict_scalars ℝ
      apply ContDiffAt.comp _ _ hm
      rw [mobiusExpression_coe, ←hP]
      exact hF

end WP.V5.Stage1.IsometricTransplant
