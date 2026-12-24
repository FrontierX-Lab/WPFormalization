import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartCompactTests
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCoreIntegration
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.EuclideanGreen

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff ComplexConjugate Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The complex spectral equation for the adjoint of the original compact
graph gives the weak Euclidean potential equation in each literal quotient
coordinate, on the conjugate of the same L² vector. -/
theorem actual_adjoint_weak_forced_equation_complex
    (f : H Γ) (eigenvalue : ℂ) (source : ActualPDE.Surface Γ → ℂ)
    (hSourceMeas : Measurable source) (hSource : MemLp source 2 (ActualPDE.surfaceArea Γ))
    (hf : (f, eigenvalue • f + hSource.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsub : tsupport φ ⊆ (chartAt ℂ p).target) :
    (∫ z : ℂ, Laplacian.laplacian φ z * conj (f ((chartAt ℂ p).symm z))) =
      (∫ z : ℂ, φ z * (-conj eigenvalue / (z.im : ℂ) ^ 2) * conj (f ((chartAt ℂ p).symm z))) +
      ∫ z : ℂ, φ z * (-conj (source ((chartAt ℂ p).symm z)) / (z.im : ℂ) ^ 2) := by
  let e := chartAt ℂ p
  let π := OrbitSurface.projection Γ
  let W := e.target
  let A : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' W
  let u (z : ℂ) := conj (f (e.symm z))
  have heMeas : Measurable e.symm := by
    change Measurable (fun z => e.symm z)
    simp only [e, oldChart_inverse]
    exact (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable
  have hu : Measurable u := Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp heMeas)
  have hAmeas : MeasurableSet A := UpperHalfPlane.measurable_coe e.open_target.measurableSet
  have hInv (z : ℍ) : e.symm (z : ℂ) = π z := by
    simp [e, π, oldChart_inverse, UpperHalfPlane.ofComplex_apply]
  have hImage : π '' A = e.source := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hInv z]
      exact e.map_target hz
    · intro hx
      have hx' : e x ∈ e.target := e.map_source hx
      have hp := oldChart_target_im Γ p (e x) hx'
      let z : ℍ := ⟨e x, hp⟩
      refine ⟨z, hx', ?_⟩
      exact (hInv z).symm.trans (e.left_inv hx)
  have hInj : InjOn π A := by
    intro x hx y hy hxy
    apply UpperHalfPlane.ext
    exact e.symm.injOn hx hy ((hInv x).trans (hxy.trans (hInv y).symm))
  have hMap := OrbitSurface.measurePreserving_projection_area_restrict Γ hAmeas hInj
  rw [show OrbitSurface.projection Γ '' A = e.source from hImage] at hMap
  have hIntegrate (F : ActualPDE.Surface Γ → ℂ) (hFm : Measurable F)
      (hFzero : ∀ x ∉ e.source, F x = 0) :
      (∫ x, F x ∂ActualPDE.surfaceArea Γ) = ∫ z in A, F (π z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero, ← hMap.map_eq]
    exact integral_map hMap.measurable.aemeasurable hFm.aestronglyMeasurable
  have hφZero (z : ℂ) (hz : z ∉ W) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hφsub h))
  have hLapZero (z : ℂ) (hz : z ∉ W) : Laplacian.laplacian φ z = 0 := by
    have hnot : z ∉ tsupport φ := fun h => hz (hφsub h)
    have hEv : φ =ᶠ[𝓝 z] (0 : ℂ → ℂ) := by
      filter_upwards [(isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    rw [(InnerProductSpace.laplacian_congr_nhds hEv).eq_of_nhds]
    change Laplacian.laplacian (fun _ : ℂ => (0 : ℂ)) z = 0
    rw [InnerProductSpace.laplacian_const (E := ℂ) (c := (0 : ℂ))]
    rfl
  have hLCont : Continuous (Laplacian.laplacian φ) :=
    continuous_euclidean_laplacian_of_smooth hφ
  obtain ⟨F, D, hF, hFc, hDc, hDlp, hFS, hDS, hDE, hChart⟩ :=
    exists_actual_chart_test Γ p φ hφ hφc hφsub
  have hFcont : Continuous F := by
    apply (OrbitSurface.continuous_iff Γ F).mpr
    have h := hF.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)
    convert h using 1
    funext z
    change F (π z) = ActualPDE.zeroExtendedLift Γ F (z : ℂ)
    unfold ActualPDE.zeroExtendedLift
    rw [dif_pos (show 0 < ((z : ℂ).im) from z.im_pos)]
  have hPair : (hF.2.toLp F, hDlp.toLp D) ∈ compactCoreGraph Γ :=
    Submodule.subset_span ⟨F, D, hF, hDlp, hFc, hDE, rfl, rfl⟩
  have hInner := sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp hf _ _ hPair)
  have hRaw :
      (∫ x, conj (D x) * f x ∂ActualPDE.surfaceArea Γ) =
        ∫ x, conj (F x) * (eigenvalue * f x + source x) ∂ActualPDE.surfaceArea Γ := by
    calc
      _ = inner ℂ (hDlp.toLp D) f := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hDlp.coeFn_toLp] with x hx
        simp only [hx, RCLike.inner_apply, mul_comm]
      _ = inner ℂ (hF.2.toLp F) (eigenvalue • f + hSource.toLp source) := hInner
      _ = _ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hF.2.coeFn_toLp, Lp.coeFn_add (eigenvalue • f) (hSource.toLp source),
          Lp.coeFn_smul eigenvalue f, hSource.coeFn_toLp] with x hFv hAdd hfv hSv
        simp only [hFv, hAdd, hfv, hSv, RCLike.inner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hConj := congrArg (starRingEnd ℂ) hRaw
  simp only [← integral_conj, map_mul, map_add, Complex.conj_conj] at hConj
  have hLeft :
      (∫ x, D x * conj (f x) ∂ActualPDE.surfaceArea Γ) =
        ∫ z : ℂ, -(Laplacian.laplacian φ z * u z) := by
    let G (z : ℂ) := -(Laplacian.laplacian φ z * u z)
    have hm : Measurable G := (hLCont.measurable.mul hu).neg
    have hZero (z : ℂ) (hz : z ∉ W) : G z = 0 := by simp [G, hLapZero z hz]
    rw [hIntegrate (fun x => D x * conj (f x))
      (hDc.measurable.mul (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable f).measurable))
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hDS h))])]
    calc
      _ = ∫ z in A, ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ) := by
        apply setIntegral_congr_fun hAmeas
        intro z hz
        change D (π z) * conj (f (π z)) = ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ)
        rw [← hInv z, (hChart z hz).2]
        dsimp only [G, u]
        rw [show (z : ℂ).im = z.im from rfl]
        ring
      _ = ∫ z : ℍ, ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hZero _ hz])
      _ = _ := integral_upper_y_sq_cancel G hm (fun z hz =>
        hZero z (fun hw => (not_lt_of_ge hz) (oldChart_target_im Γ p z hw)))
  have hRight (b : ActualPDE.Surface Γ → ℂ) (hb : Measurable b) :
      (∫ x, F x * b x ∂ActualPDE.surfaceArea Γ) =
        ∫ z : ℂ, φ z * (b (e.symm z) / (z.im : ℂ) ^ 2) := by
    let G (z : ℂ) := φ z * (b (e.symm z) / (z.im : ℂ) ^ 2)
    have hm : Measurable G :=
      hφ.continuous.measurable.mul ((hb.comp heMeas).div
        ((Complex.continuous_ofReal.measurable.comp Complex.continuous_im.measurable).pow_const 2))
    have hZero (z : ℂ) (hz : z ∉ W) : G z = 0 := by simp [G, hφZero z hz]
    rw [hIntegrate (fun x => F x * b x) (hFcont.measurable.mul hb)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hFS h))])]
    calc
      _ = ∫ z in A, ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ) := by
        apply setIntegral_congr_fun hAmeas
        intro z hz
        change F (π z) * b (π z) = ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ)
        rw [← hInv z, (hChart z hz).1]
        dsimp only [G]
        rw [show (z : ℂ).im = z.im from rfl]
        push_cast
        have hn : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
        field_simp [hn]
      _ = ∫ z : ℍ, ((z.im ^ 2 : ℝ) : ℂ) * G (z : ℂ) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hZero _ hz])
      _ = _ := integral_upper_y_sq_cancel G hm (fun z hz =>
        hZero z (fun hw => (not_lt_of_ge hz) (oldChart_target_im Γ p z hw)))
  have hIntegrable (v : H Γ) :
      Integrable (fun x => F x * conj (v x)) (ActualPDE.surfaceArea Γ) := by
    apply (L2.integrable_inner (𝕜 := ℂ) v (hF.2.toLp F)).congr
    filter_upwards [hF.2.coeFn_toLp] with x hx
    simp only [hx, RCLike.inner_apply, mul_comm]
  have hInt₁ : Integrable (fun x => F x * (conj eigenvalue * conj (f x)))
      (ActualPDE.surfaceArea Γ) := by
    convert (hIntegrable f).const_mul (conj eigenvalue) using 1
    funext x
    ring
  have hInt₂ : Integrable (fun x => F x * conj (source x)) (ActualPDE.surfaceArea Γ) := by
    apply (hIntegrable (hSource.toLp source)).congr
    filter_upwards [hSource.coeFn_toLp] with x hx
    rw [hx]
  have hRight₁ := hRight (fun x => conj eigenvalue * conj (f x))
    (measurable_const.mul (Complex.continuous_conj.measurable.comp
      (Lp.stronglyMeasurable f).measurable))
  have hRight₂ := hRight (fun x => conj (source x))
    (Complex.continuous_conj.measurable.comp hSourceMeas)
  simp_rw [mul_add] at hConj
  rw [hLeft, integral_neg, integral_add hInt₁ hInt₂, hRight₁, hRight₂] at hConj
  have hResult := congrArg Neg.neg hConj
  rw [neg_neg, neg_add, ← integral_neg, ← integral_neg] at hResult
  exact hResult.trans (congrArg₂ (· + ·)
    (integral_congr_ae (ae_of_all _ (fun z => by
      change -(φ z * (conj eigenvalue * u z / (z.im : ℂ) ^ 2)) = _
      ring)))
    (integral_congr_ae (ae_of_all _ (fun z => by
      change -(φ z * (conj (source (e.symm z)) / (z.im : ℂ) ^ 2)) = _
      ring))))

/-- The real eigenvalue equation for the adjoint of the original compact
graph gives the weak Euclidean potential equation in each literal quotient
coordinate, on the conjugate of the same L² vector. -/
theorem actual_adjoint_weak_forced_equation
    (f : H Γ) (eigenvalue : ℝ) (source : ActualPDE.Surface Γ → ℂ)
    (hSourceMeas : Measurable source) (hSource : MemLp source 2 (ActualPDE.surfaceArea Γ))
    (hf : (f, (eigenvalue : ℂ) • f + hSource.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsub : tsupport φ ⊆ (chartAt ℂ p).target) :
    (∫ z : ℂ, Laplacian.laplacian φ z * conj (f ((chartAt ℂ p).symm z))) =
      (∫ z : ℂ, φ z * (-(eigenvalue : ℂ) / (z.im : ℂ) ^ 2) * conj (f ((chartAt ℂ p).symm z))) +
      ∫ z : ℂ, φ z * (-conj (source ((chartAt ℂ p).symm z)) / (z.im : ℂ) ^ 2) := by
  simpa only [Complex.conj_ofReal] using actual_adjoint_weak_forced_equation_complex Γ f
    (eigenvalue : ℂ) source hSourceMeas hSource hf p φ hφ hφc hφsub

/-- The real eigenvalue equation for the adjoint of the original compact
graph gives the weak Euclidean potential equation in each literal quotient
coordinate, on the conjugate of the same L² vector. -/
theorem actual_adjoint_weak_eigen_equation
    (f : H Γ) (eigenvalue : ℝ) (hf : (f, (eigenvalue : ℂ) • f) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsub : tsupport φ ⊆ (chartAt ℂ p).target) :
    (∫ z : ℂ, Laplacian.laplacian φ z * conj (f ((chartAt ℂ p).symm z))) =
      ∫ z : ℂ, φ z * (-(eigenvalue : ℂ) / (z.im : ℂ) ^ 2) * conj (f ((chartAt ℂ p).symm z)) := by
  have hf' : (f, (eigenvalue : ℂ) • f + (MemLp.zero : MemLp (0 : ActualPDE.Surface Γ → ℂ)
      2 (ActualPDE.surfaceArea Γ)).toLp 0) ∈ (compactCoreGraph Γ).adjoint := by
    simpa using hf
  simpa using actual_adjoint_weak_forced_equation Γ f eigenvalue 0 measurable_const
    MemLp.zero hf' p φ hφ hφc hφsub

end WP.V5.Task2.CriticalMoving.ActualOperator
