import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHuangPolynomial
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.ListedActual

/-! The listed eigenmodes in the actual low count are the eigenvectors
of the very same bounded physical multiplier used in the trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualTraceReview

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.SourceEigenfunctionRealization WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel
open Set MeasureTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- The physical L² class of the actual source eigenfunction, with its
given actual PDE and spectral multiplicity indexing. -/
def listedActualDetectorMode (j : ℕ) (ell : ℝ) (he : S.positiveEigenvalue X j = some ell) :
    Lp ℂ 2 (A.ambient.model g n X).surface.area :=
  (R.equation g n X j ell he).1.toLp (R.eigenfunction g n X j)

theorem listedActualDetectorMode_eigen (hn : 1 ≤ n)
    (b : HuangBump) (j : ℕ) (ell : ℝ) (he : S.positiveEigenvalue X j = some ell)
    (hq : ell < 1/4) :
    actualHuangBumpOperator A.ambient B W g n hs X hn b
      (listedActualDetectorMode A S R g n X j ell he) =
        (exceptionalMultiplier b ell : ℂ) • listedActualDetectorMode A S R g n X j ell he := by
  let T := (A.ambient.model g n X).surface
  let l := sourceLift W g n hs X
  let φ := R.eigenfunction g n X j
  let f := actualRepresentative T (A.complete_domain g n X) (B.regularity g n hs X) l φ
  let U := sourceNativeL2Equiv T (A.complete_domain g n X) l
  let e := (WP.V5.Stage1.CoherentLift.sourceIsometry T (A.complete_domain g n X) l).toHomeomorph.toMeasurableEquiv
  have hφ : MemLp φ 2 T.area := (R.equation g n X j ell he).1
  obtain ⟨hf,_,_,_⟩ := listed_source_eigenfunction_actual_section A B W S R g n hs X j ell he
  change ActualPDE.IsEigenSection l.group ell f at hf
  have hIsom : f = φ ∘ e := by
    funext x
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
    calc
      f (OrbitSurface.projection l.group z) = φ (T.project z) :=
        actualRepresentative_project T (A.complete_domain g n X) (B.regularity g n hs X) l φ z
      _ = (φ ∘ e) (OrbitSurface.projection l.group z) :=
        congrArg φ (WP.V5.Stage1.CoherentLift.sourceIsometry_projection
          T (A.complete_domain g n X) l z).symm
  let hm := WP.V5.Stage1.CoherentLift.sourceIsometry_area T (A.complete_domain g n X) l
  have hLp : hf.1.2.toLp f = (hφ.comp_measurePreserving hm).toLp (φ ∘ e) := by
    apply Lp.ext
    filter_upwards [hf.1.2.coeFn_toLp,
      (hφ.comp_measurePreserving hm).coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun hIsom x).trans hy.symm)
  have hU : U (hf.1.2.toLp f) = listedActualDetectorMode A S R g n X j ell he := by
    rw [hLp]
    exact sourceNativeL2Equiv_comp_toLp T (A.complete_domain g n X) l φ hφ
  let hGraph := ActualOperator.closedDifferentialGraph_singleValued l.group
  have hMem : hf.1.2.toLp f ∈ PartialSpectral.eigenspace (ActualOperator.laplacian l.group hGraph) ell :=
    (Set.ext_iff.mp (ActualOperator.eigenspace_carrier_eq_pde l.group hGraph ell) _).mpr ⟨f,hf,rfl⟩
  have hEig := actualHuangContinuousOperator_eigen A.ambient B W g n hs X hn
    (traceMovingMultiplier b) ell (S.positive X j ell he).le hq (hf.1.2.toLp f) hMem
  change actualHuangContinuousOperator A.ambient B W g n hs X hn (traceMovingMultiplier b)
    (U (hf.1.2.toLp f)) = (laplaceValue (traceMovingMultiplier b) ell : ℂ) • U (hf.1.2.toLp f) at hEig
  have hScalar : laplaceValue (traceMovingMultiplier b) ell = exceptionalMultiplier b ell := by
    rw [laplaceValue,laplaceParameter_of_le ell hq.le,coordinate_fourier,Complex.ofReal_re,
      trace_moving_multiplier_coordinate]
  rw [hU,hScalar] at hEig
  exact hEig

theorem listedActualDetectorMode_inner
    (i j : ℕ) (ell μ : ℝ)
    (hi : S.positiveEigenvalue X i = some ell) (hj : S.positiveEigenvalue X j = some μ) :
    inner ℂ (listedActualDetectorMode A S R g n X i ell hi)
      (listedActualDetectorMode A S R g n X j μ hj) = if i=j then 1 else 0 := by
  rw [L2.inner_def,← R.orthonormal g n X i j ell μ hi hj]
  apply integral_congr_ae
  filter_upwards [(R.equation g n X i ell hi).1.coeFn_toLp,
    (R.equation g n X j μ hj).1.coeFn_toLp] with x hx hy
  change inner ℂ ((R.equation g n X i ell hi).1.toLp (R.eigenfunction g n X i) x)
    ((R.equation g n X j μ hj).1.toLp (R.eigenfunction g n X j) x) = _
  rw [hx,hy]
  simp only [RCLike.inner_apply,starRingEnd_apply,mul_comm]

theorem listedActualDetectorMode_constant_orthogonal
    (j : ℕ) (ell : ℝ) (he : S.positiveEigenvalue X j = some ell) :
    inner ℂ (sourceNormalizedConstant A.ambient g n X)
      (listedActualDetectorMode A S R g n X j ell he) = 0 := by
  let T := (A.ambient.model g n X).surface
  let c := sourceNormalizedConstant A.ambient g n X
  let k : ℂ := ((Real.sqrt (DetectorProof.surfaceArea g n))⁻¹ : ℝ)
  have hC : (c : T.Point → ℂ) =ᵐ[T.area] fun _ => k := by
    simpa only [c,sourceNormalizedConstant,indicator_univ] using
      (indicatorConstLp_coeFn (s := univ) (p := 2) (hμs := T.finite_area)
        (hs := MeasurableSet.univ) (c := k))
  rw [L2.inner_def]
  calc
    _ = ∫ x, star k * R.eigenfunction g n X j x ∂T.area := by
      apply integral_congr_ae
      filter_upwards [hC,(R.equation g n X j ell he).1.coeFn_toLp] with x hx hy
      change inner ℂ (c x) ((R.equation g n X j ell he).1.toLp (R.eigenfunction g n X j) x) = _
      rw [hx,hy]
      simp only [RCLike.inner_apply,starRingEnd_apply,mul_comm]
    _ = _ := by rw [integral_const_mul,R.constant_orthogonal g n X j ell he,mul_zero]

theorem listedActualDetectorMode_cutoff_norm
    (L : ℝ) (Q : ℕ) (hY : 1 ≤ DetectorProof.truncationHeight L Q)
    (j : ℕ) (ell : ℝ) (he : S.positiveEigenvalue X j = some ell) :
    ‖actualTruncationCutoff A.ambient B W g n hs X (DetectorProof.truncationHeight L Q) hY
      (listedActualDetectorMode A S R g n X j ell he)‖^2 =
      retainedMass A B W S R g n hs X L Q j := by
  let T := (A.ambient.model g n X).surface
  let Y := DetectorProof.truncationHeight L Q
  let E := WP.V5.AmbientSpectral.truncation A.ambient B W g n hs X Y
  let f := R.eigenfunction g n X j
  let hF := (R.equation g n X j ell he).1
  let v := listedActualDetectorMode A S R g n X j ell he
  let w := actualTruncationCutoff A.ambient B W g n hs X Y hY v
  have hE : MeasurableSet E := (actual_truncation_area A.ambient B W g n hs X Y hY).1
  have hW : (w : T.Point → ℂ) =ᵐ[T.area] E.indicator f := by
    filter_upwards [actualTruncationCutoff_coe A.ambient B W g n hs X Y hY v,
      hF.coeFn_toLp] with x hx hy
    change w x = E.indicator v x at hx
    rw [hx]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact hy
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  have hInner : inner ℂ w w = (retainedMass A B W S R g n hs X L Q j : ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((E.indicator (fun y => Complex.normSq (f y)) x : ℝ):ℂ) ∂T.area := by
        apply integral_congr_ae
        filter_upwards [hW] with x hx
        rw [hx]
        by_cases h : x ∈ E
        · rw [indicator_of_mem h,indicator_of_mem h,RCLike.inner_apply,Complex.mul_conj]
        · rw [indicator_of_notMem h,indicator_of_notMem h]
          simp
      _ = _ := by rw [integral_complex_ofReal,integral_indicator hE]; rfl
  change ‖w‖^2 = retainedMass A B W S R g n hs X L Q j
  have hReal := congrArg Complex.re hInner
  rw [inner_self_eq_norm_sq_to_K] at hReal
  change (((‖w‖:ℝ):ℂ)^(2:ℕ)).re = (retainedMass A B W S R g n hs X L Q j : ℂ).re at hReal
  rwa [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hReal

end WP.V5.Spectral.ActualTraceReview
