import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceIntegrability
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open scoped Topology

lemma nativeLaplaceIntegrand_hasDerivAt (n : ℕ) (u x : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℂ => nativeLaplaceIntegrand n u y t)
      (nativeLaplaceIntegrand (n+1) u x t) x := by
  have he := ((hasDerivAt_id x).neg.mul_const ((t:ℂ)*u)).cexp
  have hd := ((he.const_mul ((-((t:ℂ)*u))^n)).mul_const
    (slitBorelH ((t:ℂ)*u))).mul_const u
  convert hd using 1
  · rfl
  · simp only [nativeLaplaceIntegrand, pow_succ, Pi.neg_apply, id_eq]
    ring

lemma nativeLaplaceIntegrand_uniform_bound (n : ℕ) {u : ℂ} (hunit : ‖u‖=1)
    (him : u.im≠0) {δ : ℝ} (_hδ : 0<δ) {x : ℂ}
    (hx : rayVolterraWeight (2/|u.im|)+δ≤(x*u).re) (t : ℝ) (ht : 0≤t) :
    ‖nativeLaplaceIntegrand n u x t‖≤rayVolterraRadius (2/|u.im|)*t^n*Real.exp (-δ*t) := by
  apply (nativeLaplaceIntegrand_norm_bound n hunit him x t ht).trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [rayVolterraRadius]; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

lemma nativeLaplaceMoment_hasDerivAt (n : ℕ) {u : ℂ} (hunit : ‖u‖=1)
    (him : u.im≠0) {x : ℂ} (hx : x∈nativeLaplaceDomain u) :
    HasDerivAt (nativeLaplaceMoment n u) (nativeLaplaceMoment (n+1) u x) x := by
  let δ : ℝ := ((x*u).re-rayVolterraWeight (2/|u.im|))/2
  have hδ : 0<δ := half_pos (sub_pos.mpr hx)
  let S : Set ℂ := {y | rayVolterraWeight (2/|u.im|)+δ<(y*u).re}
  have hS : S∈𝓝 x := by
    have hsOpen : IsOpen S := by apply isOpen_lt continuous_const; fun_prop
    apply hsOpen.mem_nhds
    change rayVolterraWeight (2/|u.im|)+δ<(x*u).re
    dsimp [δ]
    linarith [show rayVolterraWeight (2/|u.im|)<(x*u).re from hx]
  let bound : ℝ→ℝ := fun t => rayVolterraRadius (2/|u.im|)*t^(n+1)*Real.exp (-δ*t)
  have hbInt : Integrable bound (volume.restrict (Ioi 0)) := by
    have he := (integrableOn_natPow_exp_neg_mul (n+1) hδ).const_mul (rayVolterraRadius (2/|u.im|))
    simpa only [bound, mul_assoc] using he
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun y t => nativeLaplaceIntegrand n u y t)
    (F' := fun y t => nativeLaplaceIntegrand (n+1) u y t)
    (bound := bound) hS
    (Filter.Eventually.of_forall (fun y => (nativeLaplaceIntegrand_continuous n him y).aestronglyMeasurable))
    (nativeLaplaceMoment_integrable n hunit him hx)
    (nativeLaplaceIntegrand_continuous (n+1) him x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact nativeLaplaceIntegrand_uniform_bound (n+1) hunit him hδ hy.le t ht.le)
    hbInt
    (ae_of_all _ (fun t y _ => nativeLaplaceIntegrand_hasDerivAt n u y t))
  exact hd.2

lemma nativeLaplaceMoment_analytic {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) (n : ℕ) :
    AnalyticOnNhd ℂ (nativeLaplaceMoment n u) (nativeLaplaceDomain u) := by
  apply DifferentiableOn.analyticOnNhd _ (nativeLaplaceDomain_open u)
  intro x hx
  exact (nativeLaplaceMoment_hasDerivAt n hunit him hx).differentiableAt.differentiableWithinAt

lemma nativeLaplace_analytic {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) :
    AnalyticOnNhd ℂ (nativeLaplace u) (nativeLaplaceDomain u) :=
  nativeLaplaceMoment_analytic hunit him 0

lemma nativeLaplace_deriv {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) {x : ℂ}
    (hx : x∈nativeLaplaceDomain u) : deriv (nativeLaplace u) x=nativeLaplaceMoment 1 u x :=
  (nativeLaplaceMoment_hasDerivAt 0 hunit him hx).deriv

lemma nativeLaplace_second_deriv {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) {x : ℂ}
    (hx : x∈nativeLaplaceDomain u) : deriv (deriv (nativeLaplace u)) x=nativeLaplaceMoment 2 u x := by
  have he : deriv (nativeLaplace u)=ᶠ[𝓝 x] nativeLaplaceMoment 1 u := by
    filter_upwards [(nativeLaplaceDomain_open u).mem_nhds hx] with y hy
    exact nativeLaplace_deriv hunit him hy
  rw [he.deriv_eq]
  exact (nativeLaplaceMoment_hasDerivAt 1 hunit him hx).deriv

end WP.Analysis.PainleveBorel
