import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement

/-! A null contour can be contracted to any prescribed length before a
fixed smooth essential motion, with its actual lift and parameter. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The actual lifted point of a Euclidean disk homothety. -/
def diskScaledLift (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ 1 (fun t => (q t : ℂ)))
    (hClosed : q 0 = q 1) (u : Icc (0 : ℝ) 1) (t : ℝ) : ℍ :=
  let c := diskShrinkCurve a q hq hClosed u
  logHeightPoint (c.radial t) (c.longitudinal t)

theorem diskScaledLift_coe (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ 1 (fun t => (q t : ℂ)))
    (hClosed : q 0 = q 1) (u : Icc (0 : ℝ) 1) (t : ℝ) :
    (diskScaledLift a q hq hClosed u t : ℂ) = (a : ℂ) + (u.val : ℂ) * ((q t : ℂ) - a) :=
  diskShrinkCurve_point a q hq hClosed u t

theorem diskScaledLift_closed (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ 1 (fun t => (q t : ℂ)))
    (hClosed : q 0 = q 1) (u : Icc (0 : ℝ) 1) :
    diskScaledLift a q hq hClosed u 0 = diskScaledLift a q hq hClosed u 1 := by
  apply UpperHalfPlane.ext
  rw [diskScaledLift_coe,diskScaledLift_coe,hClosed]

theorem diskScaledLift_smooth (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hClosed : q 0 = q 1) (u : Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun t => (diskScaledLift a q (hq.of_le (by simp)) hClosed u t : ℂ)) := by
  simp only [diskScaledLift_coe]
  exact contDiff_const.add (contDiff_const.mul (hq.sub contDiff_const))

/-- The actual terminal log-height curve after the prescribed smooth
motion has acted on the scaled lifted loop. -/
def transportedDiskLogHeightCurve (A : CompactCutIsotopy Γ C) (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) : LiftedCurve :=
  let p := fun t => A.coverLift (1,diskScaledLift a q (hq.of_le (by simp)) hClosed u t)
  diskShrinkCurve a p ((A.smooth_endpoint_coverLift _ (diskScaledLift_smooth a q hq hClosed u)).of_le
    (by simp)) (congrArg (fun w => A.coverLift (1,w)) (diskScaledLift_closed a q _ hClosed u))
      ⟨1,zero_le_one,le_rfl⟩

theorem transportedDiskLogHeightCurve_closed (A : CompactCutIsotopy Γ C) (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) : (transportedDiskLogHeightCurve A a q hq hClosed u).displacement = 0 := by
  unfold transportedDiskLogHeightCurve
  apply diskShrinkCurve_displacement

theorem transportedDiskLogHeightCurve_point (A : CompactCutIsotopy Γ C) (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) (t : ℝ) :
    let c := transportedDiskLogHeightCurve A a q hq hClosed u
    logHeightPoint (c.radial t) (c.longitudinal t) =
      A.coverLift (1,diskScaledLift a q (hq.of_le (by simp)) hClosed u t) := by
  dsimp only [transportedDiskLogHeightCurve]
  apply UpperHalfPlane.ext
  rw [diskShrinkCurve_point]
  simp only [Complex.ofReal_one,one_mul,add_sub_cancel]

/-- Every prescribed positive bound can be met uniformly by all
sufficiently small positive scales, for the actual motion at this step. -/
theorem exists_short_transported_disk_log_height_curve (A : CompactCutIsotopy Γ C)
    (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ u : Icc (0 : ℝ) 1, u.val ≤ η →
      (∫ t in (0 : ℝ)..1, (transportedDiskLogHeightCurve A a q hq hClosed u).logHeightSpeed t) ≤ ε := by
  let H (w : ℂ) := (A.coverLift (1,UpperHalfPlane.ofComplex w) : ℂ)
  let M := ‖fderiv ℝ H (a : ℂ)‖ + 1
  let b := (A.coverLift (1,a)).im / 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : 0 < b := half_pos (A.coverLift (1,a)).im_pos
  have hH : ContDiffAt ℝ ∞ H (a : ℂ) := A.smooth_coverLift_plane 1 a
  have hNearD : ∀ᶠ w in 𝓝 (a : ℂ), ‖fderiv ℝ H w‖ < M :=
    (hH.continuousAt_fderiv (by simp)).norm.eventually_lt continuousAt_const (lt_add_one _)
  have hNearB : ∀ᶠ w in 𝓝 (a : ℂ), b < (H w).im := by
    apply continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp hH.continuousAt)
    change b < (A.coverLift (1,UpperHalfPlane.ofComplex (a : ℂ))).im
    rw [UpperHalfPlane.ofComplex_apply]
    exact half_lt_self (A.coverLift (1,a)).im_pos
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hNearD.and hNearB)
  let Q (t : ℝ) := (q t : ℂ)
  obtain ⟨s₀,_,hS₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (hq.continuous.sub continuous_const).norm.continuousOn
  obtain ⟨s₁,_,hS₁⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (hq.continuous_deriv (by simp)).norm.continuousOn
  let R := ‖Q s₀ - (a : ℂ)‖ + 1
  let K := ‖deriv Q s₁‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let η := min 1 (min (d / (2*R)) (ε*b/(M*K)))
  refine ⟨η,lt_min zero_lt_one (lt_min (div_pos hd (by positivity))
    (div_pos (mul_pos hε hb) (mul_pos hM hK))),min_le_left _ _,?_⟩
  intro u hu
  let S := diskScaledLift a q (hq.of_le (by simp)) hClosed u
  let p (t : ℝ) := A.coverLift (1,S t)
  have hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)) :=
    A.smooth_endpoint_coverLift S (diskScaledLift_smooth a q hq hClosed u)
  have hηR : u.val * R ≤ d / 2 := by
    have h := (le_div_iff₀ (show 0 < 2*R by positivity)).mp
      (hu.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h]
  have hηK : u.val * (M*K) ≤ ε*b :=
    (le_div_iff₀ (mul_pos hM hK)).mp
      (hu.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hIn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (S t : ℂ) ∈ ball (a : ℂ) d := by
    have hBound : ‖Q t - (a : ℂ)‖ ≤ R := (hS₀ ht).trans (le_add_of_nonneg_right zero_le_one)
    rw [mem_ball,dist_eq_norm,diskScaledLift_coe,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg u.property.1]
    exact ((mul_le_mul_of_nonneg_left hBound u.property.1).trans hηR).trans_lt (half_lt_self hd)
  have hPair (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ H (S t : ℂ)‖ < M ∧ b < (p t).im := by
    have h := hBall (hIn t ht)
    change ‖fderiv ℝ H (S t : ℂ)‖ < M ∧ b < (H (S t : ℂ)).im at h
    have hPoint : (H (S t : ℂ)).im = (p t).im := by
      change (A.coverLift (1,UpperHalfPlane.ofComplex (S t : ℂ))).im = (A.coverLift (1,S t)).im
      rw [UpperHalfPlane.ofComplex_apply]
    exact ⟨h.1,hPoint ▸ h.2⟩
  have hSpeed (t : ℝ) : (transportedDiskLogHeightCurve A a q hq hClosed u).logHeightSpeed t =
      ‖deriv (fun t => (p t : ℂ)) t‖ / (p t).im :=
    diskShrinkCurve_speed_at_unity a p (hp.of_le (by simp))
      (congrArg (fun z => A.coverLift (1,z)) (diskScaledLift_closed a q (hq.of_le (by simp)) hClosed u)) t
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (transportedDiskLogHeightCurve A a q hq hClosed u).logHeightSpeed t ≤ ε := by
    have hDerS : HasDerivAt (fun t => (S t : ℂ)) ((u.val : ℂ) * deriv Q t) t := by
      have h := (((hq.differentiable (by simp) t).hasDerivAt.sub_const (a : ℂ)).const_mul
        (u.val : ℂ)).const_add (a : ℂ)
      convert h using 1
      exact funext (diskScaledLift_coe a q _ hClosed u)
    have hDiff := (A.smooth_coverLift_plane 1 (S t)).differentiableAt (by simp)
    have hDer := (hDiff.hasFDerivAt.comp_hasDerivAt t hDerS).deriv
    have hEq : (fun x => H (S x : ℂ)) = (fun x => (p x : ℂ)) := by
      funext x
      simp only [p,H,UpperHalfPlane.ofComplex_apply]
    rw [Function.comp_def,hEq] at hDer
    have hUpper : ‖deriv (fun t => (p t : ℂ)) t‖ ≤ M * (u.val*K) := by
      rw [hDer]
      refine ((fderiv ℝ H (S t : ℂ)).le_opNorm _).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
      exact mul_le_mul (hPair t ht).1.le
        (mul_le_mul_of_nonneg_left ((hS₁ ht).trans (le_add_of_nonneg_right zero_le_one)) u.property.1)
        (mul_nonneg u.property.1 (norm_nonneg _)) hM.le
    rw [hSpeed,div_le_iff₀ (p t).im_pos]
    calc
      _ ≤ M * (u.val*K) := hUpper
      _ = u.val * (M*K) := by ring
      _ ≤ ε*b := hηK
      _ ≤ ε*(p t).im := mul_le_mul_of_nonneg_left (hPair t ht).2.le hε.le
  have hCont : Continuous (transportedDiskLogHeightCurve A a q hq hClosed u).logHeightSpeed := by
    change Continuous (fun t => (transportedDiskLogHeightCurve A a q hq hClosed u).logHeightSpeed t)
    simp_rw [hSpeed]
    exact (hp.continuous_deriv (by simp)).norm.div (Complex.continuous_im.comp hp.continuous)
      (fun t => (p t).im_pos.ne')
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, ε :=
      intervalIntegral.integral_mono_on zero_le_one (hCont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hPoint
    _ = ε := by simp

end WP.Spectral.RelativeGeodesic
