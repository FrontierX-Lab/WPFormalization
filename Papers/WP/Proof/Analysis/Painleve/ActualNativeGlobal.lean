import Papers.WP.Proof.Analysis.Painleve.PrincipalNativeGeometry
import Papers.WP.Proof.Analysis.Painleve.Borel.GluedNativeExterior
import Papers.WP.Proof.Analysis.Painleve.NativeGlobalRealization

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open WP.External.PainleveAnalytic
open scoped Topology

/-- One actual globally meromorphic PI function realizes the actual same-side
Borel-Laplace sum throughout its connected principal-branch convergence domain. -/
theorem exists_pi_realizing_principalLaplace {σ : ℝ} (hσ : |σ|=1) :
    ∃u : ℂ → ℂ, MeromorphicNFOn u univ ∧
      (∀z,AnalyticAt ℂ u z→deriv (deriv u) z=6*u z^2-6*z) ∧
      EqOn (PainleveNativeActual.nativeTransform u) (gluedNativeLaplace σ)
        (principalLaplaceDomain σ) := by
  obtain ⟨x,hx⟩ := principalLaplaceDomain_nonempty hσ
  apply PainleveNativeActual.exists_global_pi_realizing_native
    (principalLaplaceDomain_open σ) (principalLaplaceDomain_preconnected hσ) hx
    (fun _ hz => principalLaplaceDomain_coordinate_slit hz)
    ((gluedNativeLaplace_analytic hσ).mono (principalLaplaceDomain_subset σ))
  intro z hz
  exact gluedNativeLaplace_ode hσ (principalLaplaceDomain_subset σ hz)

noncomputable def actualNativePI (s : Side) : ℂ → ℂ :=
  Classical.choose (exists_pi_realizing_principalLaplace (nativeBorelSide_abs s))

/-- This is the genuine coordinate transform of the realized global PI
function, including its actual interior analytic continuation. -/
noncomputable def actualNativeSolution (s : Side) : ℂ → ℂ :=
  PainleveNativeActual.nativeTransform (actualNativePI s)

lemma actualNativePI_meromorphic (s : Side) : MeromorphicNFOn (actualNativePI s) univ :=
  (Classical.choose_spec (exists_pi_realizing_principalLaplace (nativeBorelSide_abs s))).1

lemma actualNativePI_ode (s : Side) (z : ℂ) (hz : AnalyticAt ℂ (actualNativePI s) z) :
    deriv (deriv (actualNativePI s)) z=6*(actualNativePI s z)^2-6*z :=
  (Classical.choose_spec (exists_pi_realizing_principalLaplace (nativeBorelSide_abs s))).2.1 z hz

lemma actualNativeSolution_eq_laplace (s : Side) :
    EqOn (actualNativeSolution s) (gluedNativeLaplace (-sideSign s))
      (principalLaplaceDomain (-sideSign s)) :=
  (Classical.choose_spec (exists_pi_realizing_principalLaplace (nativeBorelSide_abs s))).2.2

lemma actualNativeSolution_eventuallyEq_laplace (s : Side) {x : ℂ}
    (hx : x∈principalLaplaceDomain (-sideSign s)) :
    actualNativeSolution s =ᶠ[𝓝 x] gluedNativeLaplace (-sideSign s) := by
  filter_upwards [(principalLaplaceDomain_open _).mem_nhds hx] with z hz
  exact actualNativeSolution_eq_laplace s hz

lemma actualNativeSolution_analytic (s : Side) :
    AnalyticOnNhd ℂ (actualNativeSolution s) (principalLaplaceDomain (-sideSign s)) := by
  intro z hz
  exact ((gluedNativeLaplace_analytic (nativeBorelSide_abs s)) z
    (principalLaplaceDomain_subset _ hz)).congr
    (actualNativeSolution_eventuallyEq_laplace s hz).symm

/-- The full equation now holds at all analytic points of the logarithm
branch, with no radial lower bound and no assumed native solution package. -/
lemma actualNativeSolution_ode (s : Side) (z : ℂ)
    (hz : z/(PainleveNativeActual.action:ℂ)∈Complex.slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution s) z) :
    deriv (deriv (actualNativeSolution s)) z+deriv (actualNativeSolution s) z/z-
      actualNativeSolution s z-(actualNativeSolution s z)^2/2-(392/625:ℂ)/z^4=0 :=
  PainleveNativeActual.nativeTransform_ode_of_pi (actualNativePI s) (actualNativePI_ode s) z
    (PainleveNativeActual.slit_input_ne_zero hz) hz ha

end WP.Analysis.PainleveBorel
