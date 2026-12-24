import Papers.WP.Proof.Analysis.Painleve.Borel.NativeSectorCoverage
import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceRealDecay

/-! Exact exterior analytic/decay clauses and real-axis normalization for the
actual same-side Laplace solution. This is not a `NativeSmall` instance: its
original whole-sector analytic-locus ODE still requires actual continuation. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open WP.External.PainleveAnalytic

lemma nativeBorelSide_abs (s : Side) : |-sideSign s|=1 := by cases s <;> norm_num [sideSign]

/-- The exact `NativeSmall.analytic` clause for the actual exterior function. -/
theorem gluedNativeLaplace_native_analytic (s : Side) :
    ∀ ε : ℝ, 0<ε → ε<Real.pi/4 → ∃ R : ℝ, 0<R ∧
      AnalyticOnNhd ℂ (gluedNativeLaplace (-sideSign s)) (nativeDomain s ε R) := by
  intro ε hε hεpi
  obtain ⟨R,hR,hs⟩ := nativeDomain_subset_laplaceUnion s ε hε hεpi
  exact ⟨R,hR,(gluedNativeLaplace_analytic (nativeBorelSide_abs s)).mono hs⟩

/-- The exact `NativeSmall.right_decay` clause, uniformly in its full angle range. -/
theorem gluedNativeLaplace_native_right_decay (s : Side) :
    ∀ ε : ℝ, 0<ε → ε<Real.pi/2 → ∃ C R : ℝ, 0<C ∧ 0<R ∧
      ∀ t φ : ℝ, R≤t → |φ|≤Real.pi/2-ε →
        ‖gluedNativeLaplace (-sideSign s) (ray φ t)‖≤C*Real.rpow t (-4) :=
  gluedNativeLaplace_right_decay (nativeBorelSide_abs s)

/-- Genuine ODE on sufficiently far original sectors. The domain restriction
is explicit and is not substituted for the stronger original `NativeSmall.ode`. -/
theorem gluedNativeLaplace_native_exterior_ode (s : Side) (ε : ℝ) (hε : 0<ε) (hεpi : ε<Real.pi/4) :
    ∃ R : ℝ, 0<R ∧ ∀ z∈nativeDomain s ε R,
      deriv (deriv (gluedNativeLaplace (-sideSign s))) z+
      deriv (gluedNativeLaplace (-sideSign s)) z/z-gluedNativeLaplace (-sideSign s) z-
      (gluedNativeLaplace (-sideSign s) z)^2/2-(392/625:ℂ)/z^4=0 := by
  obtain ⟨R,hR,hs⟩ := nativeDomain_subset_laplaceUnion s ε hε hεpi
  exact ⟨R,hR,fun z hz => gluedNativeLaplace_ode (nativeBorelSide_abs s) (hs hz)⟩

/-- Literal equality with every original same-side off-ray Laplace integral.
This constructs the canonical sum; it does not classify other small solutions. -/
theorem gluedNativeLaplace_original_ray (s : Side) (φ : ℝ) (hφ : 0<φ) (hφpi : φ<Real.pi/2) :
    ∃ ξ₀ : ℝ, 0<ξ₀ ∧ ∀ ξ : ℝ, ξ₀≤ξ →
      gluedNativeLaplace (-sideSign s) (ξ:ℂ)=laplaceAlong slitBorelH (-sideSign s*φ) ξ := by
  let u : SignedLaplaceRay (-sideSign s) := ⟨Complex.exp (Complex.I*((-sideSign s*φ:ℝ):ℂ)),
    complexPhase_norm _, signed_small_phase_positive (nativeBorelSide_abs s) hφ
      (hφpi.trans (by linarith [Real.pi_pos]))⟩
  have hre : 0<u.val.re := by
    have hc := Real.cos_pos_of_mem_Ioo (show φ∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hφpi⟩)
    cases s <;> simpa [u, sideSign, Complex.exp_re, Complex.mul_re, Complex.mul_im] using hc
  obtain ⟨C,R,_,hR,he⟩ := nativeLaplace_real_fourth_order u.property.1 (signedLaplaceRay_im_ne_zero u) hre
  refine ⟨R,hR,?_⟩
  intro ξ hξ
  rw [gluedNativeLaplace_eq_on_ray (nativeBorelSide_abs s) u (he ξ hξ).1]
  exact nativeLaplace_eq_original _ _

end WP.Analysis.PainleveBorel
