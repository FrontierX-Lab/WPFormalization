import Papers.WP.Proof.Analysis.Painleve.NativeTransformJets

noncomputable section
namespace WP.Analysis.PainleveNativeActual
open Complex Filter
open scoped Topology

def nativeResidual (h : ℂ → ℂ) (x : ℂ) : ℂ :=
  deriv (deriv h) x+deriv h x/x-h x-(h x)^2/2-(392/625 : ℂ)/x^4

def piResidual (u : ℂ → ℂ) (z : ℂ) : ℂ := deriv (deriv u) z-6*u z^2+6*z

theorem nativeResidual_congr {h k : ℂ → ℂ} {x : ℂ} (he : h =ᶠ[𝓝 x] k) :
    nativeResidual h x=nativeResidual k x := by
  unfold nativeResidual
  rw [he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds]

/-- The exact differential residual identity makes the transformation valid
in both directions, for actual analytic functions and the actual derivatives. -/
theorem nativeTransform_residual (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) (hu : AnalyticAt ℂ u (coordinate x)) :
    nativeResidual (nativeTransform u) x=
      (16*fifthRoot x^6/(25*x^2))*piResidual u (coordinate x) := by
  have hq := fifthRoot_analyticAt x hx
  have hξe : ∀ᶠ y : ℂ in 𝓝 x, y/(action : ℂ)∈Complex.slitPlane := by
    have hc : Continuous (fun y : ℂ => y/(action : ℂ)) := by fun_prop
    exact (hc.tendsto x).eventually (Complex.isOpen_slitPlane.mem_nhds hx)
  have hξ0 : ∀ᶠ y : ℂ in 𝓝 x, y≠0 := eventually_ne_nhds hx0
  have hue : ∀ᶠ y : ℂ in 𝓝 x, AnalyticAt ℂ u (fifthRoot y^4) := by
    simpa only [Pi.pow_apply] using (hq.pow 4).continuousAt.tendsto.eventually hu.eventually_analyticAt
  have hDerEq : deriv (nativeTransform u) =ᶠ[𝓝 x] nativeTransform1 u := by
    filter_upwards [hξe,hξ0,hue] with y hy hy0 huy
    exact (nativeTransform_hasDerivAt u y hy0 hy huy).deriv
  have hd2 := (nativeTransform1_hasDerivAt u x hx0 hx hu).congr_of_eventuallyEq hDerEq |>.deriv
  have hd1 := (nativeTransform_hasDerivAt u x hx0 hx hu).deriv
  unfold nativeResidual
  rw [hd2,hd1]
  change nativeJet2 x (fifthRoot x) (u (fifthRoot x^4)) (deriv u (fifthRoot x^4))
      (deriv (deriv u) (fifthRoot x^4))+
    nativeJet1 x (fifthRoot x) (u (fifthRoot x^4)) (deriv u (fifthRoot x^4))/x-
    nativeJet0 x (fifthRoot x) (u (fifthRoot x^4))-
    (nativeJet0 x (fifthRoot x) (u (fifthRoot x^4)))^2/2-(392/625 : ℂ)/x^4=_
  rw [native_jet_residual_factor _ _ _ _ _ hx0 (fifthRoot_ne_zero x),fifthRoot_pow_ten x hx0]
  have he : 96*((25/192 : ℂ)*x^2)/(25*x^2)-1/2=0 := by field_simp [hx0]; ring
  rw [he,zero_mul,add_zero]
  rfl

theorem nativeTransform_residual_zero_iff (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) (hu : AnalyticAt ℂ u (coordinate x)) :
    nativeResidual (nativeTransform u) x=0 ↔ piResidual u (coordinate x)=0 := by
  rw [nativeTransform_residual u x hx0 hx hu]
  exact mul_eq_zero.trans (or_iff_right (div_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 6 (fifthRoot_ne_zero x)))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))))

/-- A genuine PI solution gives the original native equation at every analytic
point of its actual transformed function on the precise logarithm branch. -/
theorem nativeTransform_ode_of_pi (u : ℂ → ℂ)
    (hode : ∀ z, AnalyticAt ℂ u z → deriv (deriv u) z=6*u z^2-6*z)
    (x : ℂ) (hx0 : x≠0) (hx : x/(action : ℂ)∈Complex.slitPlane)
    (hh : AnalyticAt ℂ (nativeTransform u) x) : nativeResidual (nativeTransform u) x=0 := by
  have hu := nativeTransform_analytic_recovers u x hx0 hx hh
  apply (nativeTransform_residual_zero_iff u x hx0 hx hu).mpr
  unfold piResidual
  rw [hode _ hu]
  ring

end WP.Analysis.PainleveNativeActual
