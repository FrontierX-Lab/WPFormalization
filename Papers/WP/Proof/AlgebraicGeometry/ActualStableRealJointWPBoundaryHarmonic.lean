import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviInvariance
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCompactCoefficients

/-! A nonzero analytic defining function has pluriharmonic logarithmic norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Boundary

open ComplexEtale Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves

variable {d : ℕ}
local notation "V" => RealModel d
local notation "J" => rotation d
local notation "c" => complexify d

private theorem direction_pair {g : Model d → ℂ} {x : V}
    (hg : AnalyticAt ℂ g (c x)) (u : V) :
    dir (J u) (fun y => (g (c y)).re) x = -dir u (fun y => (g (c y)).im) x ∧
    dir u (fun y => (g (c y)).re) x = dir (J u) (fun y => (g (c y)).im) x := by
  have hd := (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify d).hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp x hd
  have hi := Complex.imCLM.hasFDerivAt.comp x hd
  change fderiv ℝ (Complex.reCLM ∘ g ∘ complexify d) x (J u) =
    -fderiv ℝ (Complex.imCLM ∘ g ∘ complexify d) x u ∧
    fderiv ℝ (Complex.reCLM ∘ g ∘ complexify d) x u =
      fderiv ℝ (Complex.imCLM ∘ g ∘ complexify d) x (J u)
  rw [hr.fderiv, hi.fderiv]
  change (fderiv ℂ g (c x) (c (J u))).re = -(fderiv ℂ g (c x) (c u)).im ∧
    (fderiv ℂ g (c x) (c u)).re = (fderiv ℂ g (c x) (c (J u))).im
  simp [complex_rotation, smul_eq_mul]

private theorem real_harmonic {g : Model d → ℂ} {r : V → ℝ} {x : V}
    (hg : AnalyticAt ℂ g (c x)) (he : ∀ᶠ y in 𝓝 x, r y = (g (c y)).re) (u : V) :
    dir u (dir u r) x + dir (J u) (dir (J u) r) x = 0 := by
  let s (y : V) := (g (c y)).im
  have hs : ContDiffAt ℝ ∞ s x := Complex.imCLM.contDiff.contDiffAt.comp x
    ((hg.contDiffAt.restrict_scalars ℝ).comp x (complexify d).contDiff.contDiffAt)
  have hh : dir (J u) r =ᶠ[𝓝 x] -dir u s ∧ dir u r =ᶠ[𝓝 x] dir (J u) s := by
    have h : r =ᶠ[𝓝 x] fun y => (g (c y)).re := he
    apply eventually_and.mp
    filter_upwards [h.eventuallyEq_nhds,
      (complexify d).continuousAt.eventually hg.eventually_analyticAt] with y hy ha
    simp only [dir, hy.fderiv_eq]
    exact direction_pair ha u
  change fderiv ℝ (dir u r) x u + fderiv ℝ (dir (J u) r) x (J u) = 0
  rw [hh.1.fderiv_eq, hh.2.fderiv_eq, fderiv_neg]
  unfold dir
  rw [neg_apply, second_directional _ _ hs, second_directional _ _ hs]
  rw [hs.isSymmSndFDerivAt (by simp) u (J u), add_neg_cancel]

theorem log_harmonic {f : Model d → ℂ} {x : V} (hf : AnalyticAt ℂ f (c x))
    (hn : f (c x) ≠ 0) (u : V) :
    let r : V → ℝ := fun y => Real.log (‖f (c y)‖ ^ 2)
    dir u (dir u r) x + dir (J u) (dir (J u) r) x = 0 := by
  let a := f (c x)
  let g (z : Model d) := (2 : ℂ) * (Complex.log (f z / a) + (Real.log ‖a‖ : ℂ))
  have hg : AnalyticAt ℂ g (c x) := analyticAt_const.mul <|
    (hf.div_const.clog (by rw [show a = f (c x) from rfl, div_self hn]
                           exact Complex.one_mem_slitPlane)).add analyticAt_const
  apply real_harmonic hg _ u
  filter_upwards [(complexify d).continuousAt.eventually (hf.continuousAt.eventually_ne hn)]
    with y hy
  simp [g, a, Complex.log_re, Real.log_div (norm_ne_zero_iff.mpr hy)
    (norm_ne_zero_iff.mpr hn), Real.log_pow]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Boundary
