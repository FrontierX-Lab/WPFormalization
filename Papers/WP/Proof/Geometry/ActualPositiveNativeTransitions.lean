import Papers.WP.Proof.Geometry.ActualNativeChartOrientationSigns
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- Nonvanishing is proved using the true inverse identity, not merely analyticity. -/
theorem complex_deriv_ne_zero_of_inverse (f g : ℂ → ℂ) (x : ℂ)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x))
    (hinv : (g ∘ f) =ᶠ[𝓝 x] id) : deriv f x ≠ 0 := by
  have hh := (hg.hasDerivAt.comp x hf.hasDerivAt).congr_of_eventuallyEq hinv.symm
  have heq := hh.unique (hasDerivAt_id x)
  intro hz
  rw [hz, mul_zero] at heq
  exact zero_ne_one heq

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual complex quotient-chart changes have nonzero derivative, via their actual inverse. -/
theorem actualLiftedChartTransition_deriv_ne_zero (a b : ℍ) (x : ℂ)
    (hx : x ∈ ((OrbitSurface.liftedChart Γ a).symm.trans
      (OrbitSurface.liftedChart Γ b)).source) :
    deriv ((OrbitSurface.liftedChart Γ a).symm.trans (OrbitSurface.liftedChart Γ b)) x ≠ 0 := by
  let T := (OrbitSurface.liftedChart Γ a).symm.trans (OrbitSurface.liftedChart Γ b)
  have hf := (OrbitSurface.analytic_liftedChart_transition Γ a b).contDiffAt
    (T.open_source.mem_nhds hx)
  have ht : T x ∈ ((OrbitSurface.liftedChart Γ b).symm.trans
      (OrbitSurface.liftedChart Γ a)).source := by
    simpa only [T, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] using T.map_source hx
  have hg := (OrbitSurface.analytic_liftedChart_transition Γ b a).contDiffAt
    (((OrbitSurface.liftedChart Γ b).symm.trans
      (OrbitSurface.liftedChart Γ a)).open_source.mem_nhds ht)
  have hgi : DifferentiableAt ℂ T.symm (T x) := by
    simpa only [T, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using hg.differentiableAt (show ω ≠ 0 by simp)
  apply complex_deriv_ne_zero_of_inverse T T.symm x
    (hf.differentiableAt (show ω ≠ 0 by simp)) hgi
  filter_upwards [T.open_source.mem_nhds hx] with z hz
  exact T.left_inv hz

/-- A fixed deck element identifies two actual continuous lifts on a genuine germ.
The deck exponent is not claimed constant on a whole disconnected overlap. -/
theorem actualLift_deck_germ {X : Type*} [TopologicalSpace X] (f g : X → ℍ) (x : X)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hpoint : OrbitSurface.projection Γ (f x) = OrbitSurface.projection Γ (g x))
    (hproj : (OrbitSurface.projection Γ ∘ f) =ᶠ[𝓝 x] (OrbitSurface.projection Γ ∘ g)) :
    ∃ a : Γ, g =ᶠ[𝓝 x] fun y => a • f y := by
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ (f x) (g x)).mp hpoint
  obtain ⟨U, hU, hx, hinj⟩ :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.isLocallyInjective (g x)
  have hfa : ContinuousAt (fun y => a • f y) x := (continuous_const_smul a).continuousAt.comp hf
  have hmemf : ∀ᶠ y in 𝓝 x, a • f y ∈ U :=
    hfa (by simpa only [ha] using hU.mem_nhds hx)
  have hmemg : ∀ᶠ y in 𝓝 x, g y ∈ U := hg (hU.mem_nhds hx)
  refine ⟨a, ?_⟩
  filter_upwards [hmemf, hmemg, hproj] with y hyf hyg hyp
  exact hinj hyg hyf (by
    simpa only [Function.comp_apply, OrbitSurface.projection_smul] using hyp.symm)

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- The real determinant of a genuine complex derivative is its squared norm. -/
theorem complex_realJacobian_eq_normSq (f : ℂ → ℂ) (x : ℂ)
    (hf : DifferentiableAt ℂ f x) :
    (fderiv ℝ f x).det = Complex.normSq (deriv f x) := by
  rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]

/-- Actual ambient complex atlas transitions preserve real orientation. -/
theorem actualLiftedChartTransition_realJacobian_pos (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : ℍ) (x : ℂ)
    (hx : x ∈ ((OrbitSurface.liftedChart Γ a).symm.trans
      (OrbitSurface.liftedChart Γ b)).source) :
    0 < (fderiv ℝ ((OrbitSurface.liftedChart Γ a).symm.trans
      (OrbitSurface.liftedChart Γ b)) x).det := by
  have hf := (OrbitSurface.analytic_liftedChart_transition Γ a b).contDiffAt
    (((OrbitSurface.liftedChart Γ a).symm.trans
      (OrbitSurface.liftedChart Γ b)).open_source.mem_nhds hx)
  rw [complex_realJacobian_eq_normSq _ _ (hf.differentiableAt (show ω ≠ 0 by simp))]
  exact Complex.normSq_pos.mpr (actualLiftedChartTransition_deriv_ne_zero Γ a b x hx)

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- In the same genuine primitive quarter cusp, the locally identifying deck is
an actual integer power. Only a germ, not a whole-overlap exponent, is asserted. -/
theorem actualCuspLift_power_germ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    {X : Type*} [TopologicalSpace X] (f g : X → ℍ) (x : X)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hpoint : OrbitSurface.projection Γ (f x) = OrbitSurface.projection Γ (g x))
    (hproj : (OrbitSurface.projection Γ ∘ f) =ᶠ[𝓝 x] (OrbitSurface.projection Γ ∘ g))
    (hfc : f x ∈ displacementRegion γ (1 / 4))
    (hgc : g x ∈ displacementRegion γ (1 / 4)) :
    ∃ n : ℤ, g =ᶠ[𝓝 x] fun y => (γ ^ n) • f y := by
  obtain ⟨a, ha⟩ := actualLift_deck_germ Γ f g x hf hg hpoint hproj
  have hac : (a : SL(2, ℝ)) • f x ∈ displacementRegion γ (1 / 4) := by
    change a • f x ∈ displacementRegion γ (1 / 4)
    rw [← ha.eq_of_nhds]
    exact hgc
  obtain ⟨n, hn⟩ := parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2
    (1 / 4) (by norm_num) a (f x) hfc hac
  exact ⟨n, by simpa only [hn] using ha⟩

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- The actual real-plane expression of an original SL₂ action. -/
def realMobiusPlane (P : SL(2, ℝ)) (w : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM ((Matrix.SpecialLinearGroup.mapGL ℝ P) •
    UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm w) : ℍ)

def realMobiusDerivative (P : SL(2, ℝ)) (z : ℍ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    ((UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ P) z).comp
      Complex.equivRealProdCLM.symm.toContinuousLinearMap)

theorem realMobiusPlane_hasFDerivAt (P : SL(2, ℝ)) (z : ℍ) :
    HasFDerivAt (realMobiusPlane P) (realMobiusDerivative P z) (z.re, z.im) := by
  have hP := (UpperHalfPlane.hasStrictFDerivAt_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ P) z).hasFDerivAt
  have hh := Complex.equivRealProdCLM.hasFDerivAt.comp (z.re, z.im)
    (hP.comp (z.re, z.im) Complex.equivRealProdCLM.symm.hasFDerivAt)
  convert! hh using 1

theorem realMobiusDerivative_det (P : SL(2, ℝ)) (z : ℍ) :
    (realMobiusDerivative P z).det =
      (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ P) z).det := by
  exact LinearMap.det_conj
    (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ P) z).toLinearMap
      Complex.equivRealProdCLM.toLinearEquiv

theorem realMobiusDerivative_det_pos (P : SL(2, ℝ)) (z : ℍ) :
    0 < (realMobiusDerivative P z).det := by
  rw [realMobiusDerivative_det]
  exact actualSLFrameJacobian_pos P z

/-- Between two genuine framed cusp coordinate systems, including any actual deck matrix. -/
def actualCuspFrameTransition (P Q : SL(2, ℝ)) (ell k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ambientCuspForward Q k (P • ambientCuspUpper ell v)

theorem actualCuspFrameTransition_realAnalytic (P Q : SL(2, ℝ)) (ell k : ℝ) :
    ContDiff ℝ ω (actualCuspFrameTransition P Q ell k) :=
  contMDiff_iff_contDiff.mp
    ((ambientCuspForward_realAnalytic Q k).comp (ambientCuspFrame_realAnalytic P ell))

theorem actualCuspFrameTransition_eq_model (P Q : SL(2, ℝ)) (ell k : ℝ) (v : ℝ × ℝ) :
    actualCuspFrameTransition P Q ell k v =
      positiveCuspLogPlane k (realMobiusPlane (Q⁻¹ * P) (cuspPlaneLift ell v)) := by
  have hz : UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm (cuspPlaneLift ell v)) =
      ambientCuspUpper ell v := by
    rw [cuspPlaneLift, ContinuousLinearEquiv.symm_apply_apply]
    exact UpperHalfPlane.ofComplex_apply _
  unfold realMobiusPlane
  rw [hz]
  change (k - Real.log (Q⁻¹ • (P • ambientCuspUpper ell v)).im,
      (Q⁻¹ • (P • ambientCuspUpper ell v)).re) =
    (k - Real.log ((Q⁻¹ * P) • ambientCuspUpper ell v).im,
      ((Q⁻¹ * P) • ambientCuspUpper ell v).re)
  rw [mul_smul]

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- Every actual framed cusp-to-cusp transition has positive real determinant.
An identifying deck matrix can be absorbed into P; no matching premise is used. -/
theorem actualCuspFrameTransition_realJacobian_pos (P Q : SL(2, ℝ)) (ell k : ℝ)
    (v : ℝ × ℝ) : 0 < (fderiv ℝ (actualCuspFrameTransition P Q ell k) v).det := by
  let A := Q⁻¹ * P
  let z := ambientCuspUpper ell v
  let w := A • z
  have hm : realMobiusPlane A (cuspPlaneLift ell v) = (w.re, w.im) := by
    simp only [realMobiusPlane, cuspPlaneLift, ContinuousLinearEquiv.symm_apply_apply,
      UpperHalfPlane.ofComplex_apply]
    rfl
  have hM := realMobiusPlane_hasFDerivAt A z
  have hG : HasFDerivAt (positiveCuspLogPlane k) (cuspCrossDerivative (-w.im⁻¹) 1)
      (realMobiusPlane A (cuspPlaneLift ell v)) := by
    simpa only [hm] using positiveCuspLogPlane_hasFDerivAt k (w.re, w.im) w.im_ne_zero
  have hcomp := hG.comp v (hM.comp v (cuspPlaneLift_hasFDerivAt ell v))
  have heq : actualCuspFrameTransition P Q ell k =
      positiveCuspLogPlane k ∘ realMobiusPlane A ∘ cuspPlaneLift ell := by
    funext u
    exact actualCuspFrameTransition_eq_model P Q ell k u
  rw [heq, hcomp.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  apply mul_pos
  · change 0 < (cuspCrossDerivative (-w.im⁻¹) 1).det
    rw [cuspCrossDerivative_det]
    simpa only [neg_neg, mul_one] using inv_pos.mpr w.im_pos
  · apply mul_pos
    · exact realMobiusDerivative_det_pos A z
    · change 0 < (cuspCrossDerivative 1 (-Real.exp (ell - v.1))).det
      rw [cuspCrossDerivative_det]
      nlinarith [Real.exp_pos (ell - v.1)]

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- The two explicit native coordinate formulas; these carry no unproved regularity fields. -/
inductive ActualNativePlaneKind
  | interior
  | cusp (ell : ℝ)

def ActualNativePlaneKind.valid : ActualNativePlaneKind → Set (ℝ × ℝ)
  | .interior => {v | 0 < v.1 ∧ 0 < v.2}
  | .cusp _ => univ

def ActualNativePlaneKind.forward : ActualNativePlaneKind → (ℝ × ℝ) → ℝ × ℝ
  | .interior, w => (Real.exp w.1, w.2)
  | .cusp ell, w => positiveCuspLogPlane ell w

def ActualNativePlaneKind.inverse : ActualNativePlaneKind → (ℝ × ℝ) → ℝ × ℝ
  | .interior, v => (Real.log v.1, v.2)
  | .cusp ell, v => cuspPlaneLift ell v

def ActualNativePlaneKind.upper (k : ActualNativePlaneKind) (v : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm (k.inverse v))

theorem ActualNativePlaneKind.inverse_im_pos (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) : 0 < (k.inverse v).2 := by
  cases k with
  | interior => exact hv.2
  | cusp ell => exact Real.exp_pos _

theorem ActualNativePlaneKind.coe_upper (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) :
    (k.upper v : ℂ) = Complex.equivRealProdCLM.symm (k.inverse v) := by
  exact congrArg UpperHalfPlane.coe
    (UpperHalfPlane.ofComplex_apply_of_im_pos (k.inverse_im_pos v hv))

theorem ActualNativePlaneKind.forward_inverse (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) : k.forward (k.inverse v) = v := by
  cases k with
  | interior => exact Prod.ext (Real.exp_log hv.1) rfl
  | cusp ell =>
    apply Prod.ext
    · change ell - Real.log (Real.exp (ell - v.1)) = v.1
      rw [Real.log_exp]
      ring
    · rfl

def nativeDiagonalDerivative (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem nativeDiagonalDerivative_det (a b : ℝ) : (nativeDiagonalDerivative a b).det = a * b := by
  have hm : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (nativeDiagonalDerivative a b).toLinearMap = !![a, 0; 0, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, nativeDiagonalDerivative]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hm]
  simp [Matrix.det_fin_two]

def ActualNativePlaneKind.forwardDerivative : ActualNativePlaneKind →
    (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ × ℝ
  | .interior, w => nativeDiagonalDerivative (Real.exp w.1) 1
  | .cusp _, w => cuspCrossDerivative (-w.2⁻¹) 1

def ActualNativePlaneKind.inverseDerivative : ActualNativePlaneKind →
    (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ × ℝ
  | .interior, v => nativeDiagonalDerivative v.1⁻¹ 1
  | .cusp ell, v => cuspCrossDerivative 1 (-Real.exp (ell - v.1))

theorem ActualNativePlaneKind.forward_hasFDerivAt (k : ActualNativePlaneKind) (w : ℝ × ℝ)
    (hw : 0 < w.2) : HasFDerivAt k.forward (k.forwardDerivative w) w := by
  cases k with
  | cusp ell => exact positiveCuspLogPlane_hasFDerivAt ell w hw.ne'
  | interior =>
    have hh := (Real.hasDerivAt_exp w.1).comp_hasFDerivAt w
      (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
    convert! hh.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := w)) using 1
    ext
    all_goals
      norm_num [forwardDerivative, nativeDiagonalDerivative, ContinuousLinearMap.comp,
        ContinuousLinearMap.prod, ContinuousLinearMap.inl, ContinuousLinearMap.inr]

theorem ActualNativePlaneKind.inverse_hasFDerivAt (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) : HasFDerivAt k.inverse (k.inverseDerivative v) v := by
  cases k with
  | cusp ell => exact cuspPlaneLift_hasFDerivAt ell v
  | interior =>
    have hh := (Real.hasDerivAt_log hv.1.ne').comp_hasFDerivAt v
      (hasFDerivAt_fst (𝕜 := ℝ) (p := v))
    convert! hh.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := v)) using 1
    ext
    all_goals
      norm_num [inverseDerivative, nativeDiagonalDerivative, ContinuousLinearMap.comp,
        ContinuousLinearMap.prod, ContinuousLinearMap.inl, ContinuousLinearMap.inr]

theorem ActualNativePlaneKind.forwardDerivative_det_pos (k : ActualNativePlaneKind)
    (w : ℝ × ℝ) (hw : 0 < w.2) : 0 < (k.forwardDerivative w).det := by
  cases k with
  | interior => simpa only [forwardDerivative, nativeDiagonalDerivative_det, mul_one] using
      Real.exp_pos w.1
  | cusp ell =>
    simp only [forwardDerivative, cuspCrossDerivative_det, neg_neg, mul_one]
    exact inv_pos.mpr hw

theorem ActualNativePlaneKind.inverseDerivative_det_pos (k : ActualNativePlaneKind)
    (v : ℝ × ℝ) (hv : v ∈ k.valid) : 0 < (k.inverseDerivative v).det := by
  cases k with
  | interior => simpa only [inverseDerivative, nativeDiagonalDerivative_det, mul_one] using
      inv_pos.mpr hv.1
  | cusp ell =>
    simp only [inverseDerivative, cuspCrossDerivative_det, neg_one_mul, neg_neg]
    exact Real.exp_pos _

theorem ActualNativePlaneKind.forward_realAnalyticAt (k : ActualNativePlaneKind)
    (w : ℝ × ℝ) (hw : 0 < w.2) : ContDiffAt ℝ ω k.forward w := by
  cases k with
  | interior => exact ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  | cusp ell => exact (contDiffAt_const.sub
      ((Real.contDiffAt_log.mpr hw.ne').comp w contDiffAt_snd)).prodMk contDiffAt_fst

theorem ActualNativePlaneKind.inverse_realAnalyticAt (k : ActualNativePlaneKind)
    (v : ℝ × ℝ) (hv : v ∈ k.valid) : ContDiffAt ℝ ω k.inverse v := by
  cases k with
  | interior =>
    have hh : ContDiffAt ℝ ω (fun w : ℝ × ℝ => Real.log w.1) v :=
      (Real.contDiffAt_log.mpr hv.1.ne').comp v contDiffAt_fst
    exact hh.prodMk contDiffAt_snd
  | cusp ell =>
    exact (contDiff_snd.prodMk
      (Real.contDiff_exp.comp (contDiff_const.sub contDiff_fst))).contDiffAt

/-- A genuine two-sided formula for all four native kinds, with the actual SL₂ deck matrix. -/
def actualNativePlaneTransition (k l : ActualNativePlaneKind) (A : SL(2, ℝ)) :
    (ℝ × ℝ) → ℝ × ℝ := l.forward ∘ realMobiusPlane A ∘ k.inverse

theorem actualNativePlaneTransition_realAnalyticAt (k l : ActualNativePlaneKind)
    (A : SL(2, ℝ)) (v : ℝ × ℝ) (hv : v ∈ k.valid) :
    ContDiffAt ℝ ω (actualNativePlaneTransition k l A) v := by
  let z := k.upper v
  have hz : Complex.equivRealProdCLM z = k.inverse v := by
    rw [k.coe_upper v hv, ContinuousLinearEquiv.apply_symm_apply]
  have hM : ContDiffAt ℝ ω (realMobiusPlane A) (k.inverse v) := by
    have hc : ContDiffAt ℝ ω
        (fun w : ℂ => (((Matrix.SpecialLinearGroup.mapGL ℝ A) •
          UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z :=
      ((UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A)
        (by simp) z).contDiffAt).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ω
        (fun w : ℝ × ℝ => (((Matrix.SpecialLinearGroup.mapGL ℝ A) •
          UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm w) : ℍ) : ℂ)) (z.re, z.im) :=
      ContDiffAt.comp (f := Complex.equivRealProdCLM.symm)
        (g := fun w : ℂ => (((Matrix.SpecialLinearGroup.mapGL ℝ A) •
          UpperHalfPlane.ofComplex w : ℍ) : ℂ)) (z.re, z.im) hc
          Complex.equivRealProdCLM.symm.contDiff.contDiffAt
    have he : ContDiffAt ℝ ω (realMobiusPlane A) (z.re, z.im) :=
      ContDiffAt.comp (f := fun w : ℝ × ℝ => (((Matrix.SpecialLinearGroup.mapGL ℝ A) •
          UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm w) : ℍ) : ℂ))
        (g := Complex.equivRealProdCLM) (z.re, z.im)
          Complex.equivRealProdCLM.contDiff.contDiffAt h1
    rw [← hz]
    change ContDiffAt ℝ ω (realMobiusPlane A) (z.re, z.im)
    exact he
  have hp : 0 < (realMobiusPlane A (k.inverse v)).2 :=
    (Matrix.SpecialLinearGroup.mapGL ℝ A •
      UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm (k.inverse v))).im_pos
  exact (l.forward_realAnalyticAt _ hp).comp v (hM.comp v (k.inverse_realAnalyticAt v hv))

theorem actualNativePlaneTransition_realJacobian_pos (k l : ActualNativePlaneKind)
    (A : SL(2, ℝ)) (v : ℝ × ℝ) (hv : v ∈ k.valid) :
    0 < (fderiv ℝ (actualNativePlaneTransition k l A) v).det := by
  let z := k.upper v
  have hz : (z.re, z.im) = k.inverse v := by
    change Complex.equivRealProdCLM z = _
    rw [k.coe_upper v hv, ContinuousLinearEquiv.apply_symm_apply]
  have hM : HasFDerivAt (realMobiusPlane A) (realMobiusDerivative A z) (k.inverse v) := by
    rw [← hz]
    exact realMobiusPlane_hasFDerivAt A z
  have hp : 0 < (realMobiusPlane A (k.inverse v)).2 :=
    (Matrix.SpecialLinearGroup.mapGL ℝ A •
      UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm (k.inverse v))).im_pos
  have hd := (l.forward_hasFDerivAt _ hp).comp v
    (hM.comp v (k.inverse_hasFDerivAt v hv))
  rw [show actualNativePlaneTransition k l A = l.forward ∘ realMobiusPlane A ∘ k.inverse
    from rfl, hd.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (l.forwardDerivative_det_pos _ hp)
    (mul_pos (realMobiusDerivative_det_pos A z) (k.inverseDerivative_det_pos v hv))

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

@[fun_prop] theorem nativeHalfPlanePair_continuous : Continuous nativeHalfPlanePair := by
  unfold nativeHalfPlanePair
  fun_prop

theorem ActualNativePlaneKind.upper_continuousAt (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) : ContinuousAt k.upper v := by
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω UpperHalfPlane.ofComplex
      (Complex.equivRealProdCLM.symm (k.inverse v)) :=
    real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex (k.inverse_im_pos v hv))
  have hc : ContDiffAt ℝ ω (Complex.equivRealProdCLM.symm ∘ k.inverse) v :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v (k.inverse_realAnalyticAt v hv)
  exact ContinuousAt.comp (f := Complex.equivRealProdCLM.symm ∘ k.inverse)
    (g := UpperHalfPlane.ofComplex) hi.continuousAt hc.continuousAt

theorem ActualNativePlaneKind.forward_upper (k : ActualNativePlaneKind) (v : ℝ × ℝ)
    (hv : v ∈ k.valid) : k.forward (Complex.equivRealProdCLM (k.upper v)) = v := by
  rw [k.coe_upper v hv, ContinuousLinearEquiv.apply_symm_apply]
  exact k.forward_inverse v hv

theorem actualNativePlaneTransition_eq_upper (k l : ActualNativePlaneKind)
    (A : SL(2, ℝ)) (v : ℝ × ℝ) :
    actualNativePlaneTransition k l A v =
      l.forward (Complex.equivRealProdCLM ((A • k.upper v) : ℍ)) :=
  rfl

/-- A reusable local transport argument for actual chart lifts. The equations here are
supplied below by the original native charts, rather than added to the final producer. -/
theorem actualNativeTransition_positive_extension_of_lifts
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (δ : ℝ)
    (e f : OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2))
    (k l : ActualNativePlaneKind) (P Q : SL(2, ℝ))
    (hevalid : ∀ v ∈ e.target, nativeHalfPlanePair v ∈ k.valid)
    (hfvalid : ∀ v ∈ f.target, nativeHalfPlanePair v ∈ l.valid)
    (he : ∀ v ∈ e.target, (e.symm v).val = OrbitSurface.projection Γ
      (P • k.upper (nativeHalfPlanePair v)))
    (hf : ∀ v ∈ f.target, (f.symm v).val = OrbitSurface.projection Γ
      (Q • l.upper (nativeHalfPlanePair v)))
    (u : ((e.symm.trans f).source)) :
    ∃ a : Γ,
      let A := Q⁻¹ * (a : SL(2, ℝ)) * P
      ContDiffAt ℝ ω (actualNativePlaneTransition k l A) (nativeHalfPlanePair u.val) ∧
      0 < (fderiv ℝ (actualNativePlaneTransition k l A) (nativeHalfPlanePair u.val)).det ∧
      (fun v : ((e.symm.trans f).source) => nativeHalfPlanePair ((e.symm.trans f) v.val))
        =ᶠ[𝓝 u] fun v => actualNativePlaneTransition k l A (nativeHalfPlanePair v.val) := by
  let T := e.symm.trans f
  let U := T.source
  let up (v : U) := P • k.upper (nativeHalfPlanePair v.val)
  let vp (v : U) := Q • l.upper (nativeHalfPlanePair (T v.val))
  have hvT (v : U) : T v.val ∈ f.target := (T.map_source v.property).1
  have hπ (v : U) : OrbitSurface.projection Γ (up v) = OrbitSurface.projection Γ (vp v) := by
    rw [← he v.val v.property.1, ← hf (T v.val) (hvT v)]
    exact (congrArg Subtype.val (f.left_inv v.property.2)).symm
  have hcoords : Continuous (fun v : U => nativeHalfPlanePair v.val) :=
    nativeHalfPlanePair_continuous.comp continuous_subtype_val
  have hT : Continuous (fun v : U => T v.val) := T.continuousOn.domRestrict
  have htcoords : Continuous (fun v : U => nativeHalfPlanePair (T v.val)) :=
    nativeHalfPlanePair_continuous.comp hT
  have hk : ContinuousAt (fun v : U => k.upper (nativeHalfPlanePair v.val)) u :=
    ContinuousAt.comp (f := fun v : U => nativeHalfPlanePair v.val) (g := k.upper)
      (k.upper_continuousAt _ (hevalid u.val u.property.1)) hcoords.continuousAt
  have hl : ContinuousAt (fun v : U => l.upper (nativeHalfPlanePair (T v.val))) u :=
    ContinuousAt.comp (f := fun v : U => nativeHalfPlanePair (T v.val)) (g := l.upper)
      (l.upper_continuousAt _ (hfvalid (T u.val) (hvT u))) htcoords.continuousAt
  have hp : ContinuousAt up u := (continuous_const_smul P).continuousAt.comp hk
  have hq : ContinuousAt vp u := (continuous_const_smul Q).continuousAt.comp hl
  obtain ⟨a, ha⟩ := actualLift_deck_germ Γ up vp u hp hq (hπ u)
    (Filter.Eventually.of_forall hπ)
  refine ⟨a, actualNativePlaneTransition_realAnalyticAt k l _ _
    (hevalid u.val u.property.1), actualNativePlaneTransition_realJacobian_pos k l _ _
    (hevalid u.val u.property.1), ?_⟩
  filter_upwards [ha] with v hv
  have hh := congrArg (fun z : ℍ => l.forward (Complex.equivRealProdCLM ((Q⁻¹ • z) : ℍ))) hv
  have hl := l.forward_upper (nativeHalfPlanePair (T v.val)) (hfvalid _ (hvT v))
  change l.forward (Complex.equivRealProdCLM ((Q⁻¹ • (Q • l.upper _)) : ℍ)) =
    l.forward (Complex.equivRealProdCLM ((Q⁻¹ • (a • (P • k.upper _))) : ℍ)) at hh
  rw [inv_smul_smul, hl] at hh
  rw [actualNativePlaneTransition_eq_upper, mul_smul, mul_smul]
  exact hh

end WP.Geometry.HyperbolicCusps
