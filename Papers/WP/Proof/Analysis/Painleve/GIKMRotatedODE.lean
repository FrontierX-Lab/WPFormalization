import Papers.WP.Proof.Analysis.Painleve.GIKMRotationAlgebra

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Filter Complex
open scoped Topology

/-- The exact fifth-root symmetry preserves the original PI normalization
at every actual analytic point. -/
lemma pi_rotated_ode (u : ℂ → ℂ) (hu : ∀z,AnalyticAt ℂ u z→
    deriv (deriv u) z=6*u z^2-6*z) (c : ℂ) (hc : c^5=1) (z : ℂ)
    (ha : AnalyticAt ℂ (fun z => c^2*u (c*z)) z) :
    deriv (deriv (fun z => c^2*u (c*z))) z=6*(c^2*u (c*z))^2-6*z := by
  have hc0 : c≠0 := by intro he; simp [he] at hc
  have hmul : AnalyticAt ℂ (fun z : ℂ => c*z) z := analyticAt_const.mul analyticAt_id
  have hder : deriv (fun z : ℂ => c*z) z=c := by
    simp
  have hcomp : AnalyticAt ℂ (fun z => u (c*z)) z := by
    have hh := ha.div analyticAt_const (pow_ne_zero 2 hc0)
    convert hh using 1
    funext w
    change u (c*w)=(c^2*u (c*w))/c^2
    field_simp [hc0]
  have hau : AnalyticAt ℂ u (c*z) :=
    (analyticAt_comp_iff_of_deriv_ne_zero hmul (by rwa [hder])).mp hcomp
  have hd (w : ℂ) (hw : AnalyticAt ℂ u (c*w)) :
      HasDerivAt (fun z => c^2*u (c*z)) (c^3*deriv u (c*w)) w := by
    apply ((hw.differentiableAt.hasDerivAt.comp w ((hasDerivAt_id w).const_mul c)).const_mul (c^2)).congr_deriv
    ring
  have he : deriv (fun z => c^2*u (c*z)) =ᶠ[𝓝 z] (fun z => c^3*deriv u (c*z)) := by
    have hh : ∀ᶠw in 𝓝 z,AnalyticAt ℂ u (c*w) :=
      hmul.continuousAt.tendsto.eventually hau.eventually_analyticAt
    filter_upwards [hh] with w hw
    exact (hd w hw).deriv
  have hd2 : HasDerivAt (fun z => c^3*deriv u (c*z)) (c^4*deriv (deriv u) (c*z)) z := by
    apply ((hau.deriv.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)).const_mul (c^3)).congr_deriv
    ring
  rw [he.deriv_eq,hd2.deriv,hu _ hau]
  calc
    _ = 6*(c^2*u (c*z))^2-6*c^5*z := by ring
    _ = _ := by rw [hc]; ring

end WP.Analysis.PainleveGIKMActual
