import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Papers.WP.Proof.Local.Representation.FrameRooting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Module
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap


noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Convolution ENNReal
open WP.V5.Local.Representation

namespace WP.V5.AmbientSpectral

/-- Differentiating the integral against the original compact frame-angle law
preserves smoothness in open parameters. A smooth bump equal to one on the
angle interval lets the existing parametric convolution theorem apply. -/
theorem contDiffOn_frameAngleIntegral {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P} (hU : IsOpen U) (F : P → ℝ → E)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∫ θ, F p θ ∂rotationAngleLaw) U := by
  letI := rotationAngleLaw_isProbability
  let V := Ioo (-1 : ℝ) (Real.pi + 1)
  have hAV : Icc (0 : ℝ) Real.pi ⊆ V := by
    intro θ hθ
    change -1 < θ ∧ θ < Real.pi + 1
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨η, hη, _, hηV, hηOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := V) isOpen_Ioo isClosed_Icc hAV
  let K := Icc (-(Real.pi + 1)) (1 : ℝ)
  let g (p : P) (θ : ℝ) := η (-θ) • F p (-θ)
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let f : ℝ → ℝ := fun _ => 1
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (U ×ˢ univ) := by
    have hR : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => (p.1, -p.2)) := contDiff_fst.prodMk contDiff_snd.neg
    have hMap : MapsTo (fun p : P × ℝ => (p.1, -p.2)) (U ×ˢ (univ : Set ℝ)) (U ×ˢ (univ : Set ℝ)) := by
      intro p hp
      exact ⟨hp.1, mem_univ _⟩
    have hF' := hF.comp hR.contDiffOn hMap
    exact ((hη.comp contDiff_snd.neg).contDiffOn.smul hF')
  have hSupport (p : P) (θ : ℝ) (_ : p ∈ U) (hθ : θ ∉ K) : g p θ = 0 := by
    have hZero : η (-θ) = 0 := by
      by_contra hne
      have hV : -θ ∈ V := hηV ▸ (show -θ ∈ Function.support η from hne)
      exact hθ ⟨by linarith [hV.2], by linarith [hV.1]⟩
    simp [g, hZero]
  have hAvg := contDiffOn_convolution_right_with_param (μ := rotationAngleLaw)
    (n := (⊤ : ℕ∞)) L hU (show IsCompact K from isCompact_Icc) hSupport
    (locallyIntegrable_const (1 : ℝ)) hG
  have hEval : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P => (f ⋆[L, rotationAngleLaw] g p) 0) U :=
    hAvg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp, mem_univ _⟩)
  refine hEval.congr fun p _ => ?_
  rw [convolution_def]
  have hAngle : ∀ᵐ θ ∂rotationAngleLaw, θ ∈ Ico (0 : ℝ) Real.pi := by
    rw [rotationAngleLaw]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ico) _
  apply integral_congr_ae
  filter_upwards [hAngle] with θ hθ
  have hOne := (hηOne θ).mp (Ico_subset_Icc_self hθ)
  simp only [L, f, g, ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg, hOne, one_smul]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial WP.V5.Stage1.MarkedQuotientTransport

namespace WP.V5.AmbientSpectral

private def axisComplex (t : ℝ) : ℂ := Complex.I * (Real.exp t : ℂ)

private theorem axisComplex_eq (t : ℝ) : axisComplex t = ((axis t : ℍ) : ℂ) := by
  apply Complex.ext <;>
    simp only [axisComplex, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      axis_re, axis_im, zero_mul, mul_zero, one_mul, zero_add, sub_zero]

private def rotatedAxisComplex (p : ℝ × ℝ) : ℂ :=
  let c : ℂ := Real.cos p.2
  let s : ℂ := Real.sin p.2
  (c * axisComplex p.1 + s) / (-s * axisComplex p.1 + c)

private theorem rotatedAxisComplex_eq (t θ : ℝ) :
    rotatedAxisComplex (t, θ) = ↑(Representation.rotation θ • axis t : ℍ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Representation.rotation, rotatedAxisComplex, axisComplex_eq]

private theorem rotatedAxisComplex_contDiff : ContDiff ℝ (⊤ : ℕ∞) rotatedAxisComplex := by
  let c : ℝ × ℝ → ℂ := fun p => Real.cos p.2
  let s : ℝ × ℝ → ℂ := fun p => Real.sin p.2
  let a : ℝ × ℝ → ℂ := fun p => axisComplex p.1
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd)
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst))
  have hne : ∀ p, -s p * a p + c p ≠ 0 := by
    rintro ⟨t, θ⟩
    simpa [a, c, s, Representation.rotation, axisComplex_eq] using
      mobius_denominator_ne_zero (Representation.rotation θ) (axis t)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p => (c p * a p + s p) / (-s p * a p + c p))
  simp only [div_eq_mul_inv]
  exact ((hc.mul ha).add hs).mul (((hs.neg.mul ha).add hc).fun_inv hne)

private theorem sectionFrame_smul_coe (z w : ℍ) :
    (↑(z.toSL2R • w : ℍ) : ℂ) = (z.re : ℂ) + (z.im : ℂ) * (w : ℂ) := by
  have hRoot : ((Real.sqrt z.im : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr z.im_pos)
  have hSquare : ((Real.sqrt z.im : ℝ) : ℂ) ^ 2 = (z.im : ℂ) := by
    exact_mod_cast Real.sq_sqrt z.im_pos.le
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [UpperHalfPlane.coe_toSL2R, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.of_apply, Matrix.empty_val', Algebra.algebraMap_self_apply,
    Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hRoot]
  linear_combination (w : ℂ) * hSquare

/-- The covering spherical point uses a different real affine chart at each
center. This is the exact existing Iwasawa frame evaluated at the actual axis. -/
def nativeSphericalPointCoordinate (p : (ℝ × ℂ) × ℝ) : ℂ :=
  (p.1.2.re : ℂ) + (p.1.2.im : ℂ) * rotatedAxisComplex (p.1.1, p.2)

@[simp] theorem nativeSphericalPointCoordinate_eq (t θ : ℝ) (z : ℍ) :
    nativeSphericalPointCoordinate ((t, (z : ℂ)), θ) =
      ↑(modelFrame (z, θ) • axis t : ℍ) := by
  rw [modelFrame, mul_smul, WP.V5.RootedHolonomy.psl_mk_smul, WP.V5.RootedHolonomy.psl_mk_smul,
    sectionFrame_smul_coe]
  simp only [nativeSphericalPointCoordinate, rotatedAxisComplex_eq, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]

theorem nativeSphericalPointCoordinate_contDiff : ContDiff ℝ (⊤ : ℕ∞) nativeSphericalPointCoordinate := by
  have hz : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℂ) × ℝ => p.1.2) := contDiff_snd.comp contDiff_fst
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℂ) × ℝ => (p.1.1, p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hz))).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hz)).mul
      (rotatedAxisComplex_contDiff.comp ht))

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The original spherical mean of a smooth point function is jointly smooth
in time and the original covering position. -/
theorem originalNativeAngularMean_contDiffOn (u : ActualPDE.Surface l.group → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u) ActualPDE.upperHalfPlaneSet) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ =>
      ActualPDE.zeroExtendedLift l.group (originalNativeAngularMean Γ l p.1 u) p.2)
      (univ ×ˢ ActualPDE.upperHalfPlaneSet) := by
  let U : Set (ℝ × ℂ) := univ ×ˢ ActualPDE.upperHalfPlaneSet
  let F (p : ℝ × ℂ) (θ : ℝ) :=
    ActualPDE.zeroExtendedLift l.group u (nativeSphericalPointCoordinate (p, θ))
  have hU : IsOpen U := isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)
  have hMap : MapsTo nativeSphericalPointCoordinate (U ×ˢ univ) ActualPDE.upperHalfPlaneSet := by
    rintro ⟨⟨t, z⟩, θ⟩ hz
    let w : ℍ := ⟨z, hz.1.2⟩
    change 0 < (nativeSphericalPointCoordinate ((t, (w : ℂ)), θ)).im
    rw [nativeSphericalPointCoordinate_eq]
    exact (modelFrame (w, θ) • axis t).im_pos
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ) :=
    hu.comp nativeSphericalPointCoordinate_contDiff.contDiffOn hMap
  refine (contDiffOn_frameAngleIntegral hU F hF).congr ?_
  rintro ⟨t, z⟩ hz
  let w : ℍ := ⟨z, hz.2⟩
  change ActualPDE.zeroExtendedLift l.group (originalNativeAngularMean Γ l t u) (w : ℂ) =
    ∫ θ, F (t, (w : ℂ)) θ ∂rotationAngleLaw
  simp only [ActualPDE.zeroExtendedLift, show 0 < (w : ℂ).im from w.im_pos, dite_eq_left,
    originalNativeAngularMean_projection]
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by
    dsimp only [F]
    rw [nativeSphericalPointCoordinate_eq]
    have hPos : 0 < ((modelFrame (w, θ) • axis t : ℍ) : ℂ).im :=
      (modelFrame (w, θ) • axis t : ℍ).im_pos
    simp only [ActualPDE.zeroExtendedLift, hPos, dite_eq_left] <;> rfl

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ComplexConjugate
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

private theorem diagonal_mul_halfTurn_mul_diagonal (t : ℝ) :
    diagonal t * Representation.rotation (Real.pi / 2) * diagonal t = Representation.rotation (Real.pi / 2) := by
  apply Subtype.ext
  change (diagonal t).val * (Representation.rotation (Real.pi / 2)).val * (diagonal t).val =
    (Representation.rotation (Real.pi / 2)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [WP.Geometry.HyperbolicModel.Axial.diagonal, Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n,
      Matrix.diagonal_apply, Representation.rotation, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_ne_zero, mul_comm, mul_left_comm, mul_assoc]

private def reverseGeodesicFrame (Γ : SurfaceGroup) (t : ℝ) : FrameBundle Γ → FrameBundle Γ :=
  frameRight Γ (QuotientGroup.mk (diagonal t * Representation.rotation (Real.pi / 2)) : PSL2)

private theorem reverseGeodesicFrame_preserving (Γ : SurfaceGroup) (t : ℝ) :
    MeasurePreserving (reverseGeodesicFrame Γ t) (frameMeasure Γ) (frameMeasure Γ) :=
  actual_frameRight_measurePreserving Γ
    (QuotientGroup.mk (diagonal t * Representation.rotation (Real.pi / 2)) : PSL2)

/-- The physical frame reversal exchanges the actual starting and terminal
base points of each geodesic segment. -/
private theorem reverseGeodesicFrame_endpoints (Γ : SurfaceGroup) (t : ℝ) (q : FrameBundle Γ) :
    frameBase Γ (reverseGeodesicFrame Γ t q) = frameBase Γ (nativeGeodesicFlow Γ t q) ∧
    frameBase Γ (nativeGeodesicFlow Γ t (reverseGeodesicFrame Γ t q)) = frameBase Γ q := by
  induction q using Quotient.inductionOn with
  | h g =>
    change frameBase Γ (reverseGeodesicFrame Γ t (frameProjection Γ g)) =
      frameBase Γ (nativeGeodesicFlow Γ t (frameProjection Γ g)) ∧
      frameBase Γ (nativeGeodesicFlow Γ t (reverseGeodesicFrame Γ t (frameProjection Γ g))) =
        frameBase Γ (frameProjection Γ g)
    simp only [reverseGeodesicFrame, nativeGeodesicFlow, frameRight_projection, frameBase_projection]
    have hFix : (QuotientGroup.mk (Representation.rotation (Real.pi / 2)) : PSL2) • UpperHalfPlane.I =
        UpperHalfPlane.I := by rw [WP.V5.RootedHolonomy.psl_mk_smul, rotation_smul_I]
    constructor
    · simp only [QuotientGroup.mk_mul, mul_smul, hFix]
    · rw [mul_assoc g, ← QuotientGroup.mk_mul, diagonal_mul_halfTurn_mul_diagonal, mul_smul, hFix]

/-- Reversing the original measured frames proves symmetry of the actual
geodesic spherical average on the original area Hilbert space. -/
theorem actualSphericalAverage_inner_rev (Γ : SurfaceGroup) (t : ℝ)
    (f g : Lp ℂ 2 (area Γ)) :
    inner ℂ f (actualSphericalAverage Γ t g) = inner ℂ (actualSphericalAverage Γ t f) g := by
  let F (q : FrameBundle Γ) :=
    inner ℂ (f (frameBase Γ q)) (g (frameBase Γ (nativeGeodesicFlow Γ t q)))
  let K (q : FrameBundle Γ) :=
    inner ℂ (g (frameBase Γ q)) (f (frameBase Γ (nativeGeodesicFlow Γ t q)))
  let r := reverseGeodesicFrame Γ t
  let J := actualFrameLiftL2 Γ
  let U := actualFrameFlowL2 Γ t
  have hF : Integrable F (frameMeasure Γ) := by
    apply (L2.integrable_inner (J f) (U (J g))).congr
    have hf := Lp.coeFn_compMeasurePreserving f (frameBase_measurePreserving Γ)
    have hg := Lp.coeFn_compMeasurePreserving g (frameBase_measurePreserving Γ)
    have hPres := actual_frameRight_measurePreserving Γ (QuotientGroup.mk (diagonal t) : PSL2)
    have hU := Lp.coeFn_compMeasurePreserving (J g) hPres
    have hgShift := hPres.quasiMeasurePreserving.ae hg
    filter_upwards [hf, hU, hgShift] with q h₁ h₂ h₃
    change J f q = f (frameBase Γ q) at h₁
    change U (J g) q = J g (nativeGeodesicFlow Γ t q) at h₂
    change J g (nativeGeodesicFlow Γ t q) = g (frameBase Γ (nativeGeodesicFlow Γ t q)) at h₃
    simp only [F, h₁, h₂, h₃]
  have hPres := reverseGeodesicFrame_preserving Γ t
  have hMapped : AEStronglyMeasurable F ((frameMeasure Γ).map r) := by
    rw [show (frameMeasure Γ).map r = frameMeasure Γ from hPres.map_eq]
    exact hF.aestronglyMeasurable
  have hChange : (∫ q, F (r q) ∂frameMeasure Γ) = ∫ q, F q ∂frameMeasure Γ := by
    rw [← integral_map hPres.measurable.aemeasurable hMapped, hPres.map_eq]
  calc
    _ = ∫ q, F q ∂frameMeasure Γ := actualSphericalAverage_inner Γ t f g
    _ = ∫ q, F (r q) ∂frameMeasure Γ := hChange.symm
    _ = ∫ q, conj (K q) ∂frameMeasure Γ := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        obtain ⟨h₀, h₁⟩ := reverseGeodesicFrame_endpoints Γ t q
        change inner ℂ (f (frameBase Γ (reverseGeodesicFrame Γ t q)))
          (g (frameBase Γ (nativeGeodesicFlow Γ t (reverseGeodesicFrame Γ t q)))) = _
        rw [h₀, h₁]
        exact (inner_conj_symm (f (frameBase Γ (nativeGeodesicFlow Γ t q))) (g (frameBase Γ q))).symm
    _ = _ := by
      rw [integral_conj, ← actualSphericalAverage_inner Γ t g f]
      exact inner_conj_symm _ _

end WP.V5.AmbientSpectral
