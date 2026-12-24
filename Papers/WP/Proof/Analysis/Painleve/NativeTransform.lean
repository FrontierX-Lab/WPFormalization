import Papers.WP.Proof.Analysis.Painleve.NativeCoordinate

noncomputable section
namespace WP.Analysis.PainleveNativeActual
open Complex Filter
open scoped Topology

/-- The exact original dependent-variable transformation, now for any actual
complex function rather than a not-yet-constructed GIKM package. -/
def nativeTransform (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  u (coordinate x)/fifthRoot x^2-1+4/(25*x^2)

theorem nativeTransform_reconstruct (u : ℂ → ℂ) (x : ℂ) :
    (nativeTransform u x+1-4/(25*x^2))*fifthRoot x^2=u (coordinate x) := by
  unfold nativeTransform
  field_simp [fifthRoot_ne_zero x]
  ring

theorem nativeTransform_analyticAt (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) (hu : AnalyticAt ℂ u (coordinate x)) :
    AnalyticAt ℂ (nativeTransform u) x := by
  have hq := fifthRoot_analyticAt x hx
  exact (((hu.comp (coordinate_analyticAt x hx)).div (hq.pow 2)
    (pow_ne_zero 2 (fifthRoot_ne_zero x))).sub analyticAt_const).add
      (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)))

/-- Regularity of the transformed function recovers actual regularity of u;
a totalized pole value cannot be mistaken for an analytic solution point. -/
theorem nativeTransform_analytic_recovers (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) (hh : AnalyticAt ℂ (nativeTransform u) x) :
    AnalyticAt ℂ u (coordinate x) := by
  have hq := fifthRoot_analyticAt x hx
  have heq : (fun z => u (coordinate z))=
      (fun z => (nativeTransform u z+1-4/(25*z^2))*fifthRoot z^2) := by
    funext z
    exact (nativeTransform_reconstruct u z).symm
  have hcomp : AnalyticAt ℂ (fun z => u (coordinate z)) x := by
    rw [heq]
    apply AnalyticAt.mul _ (hq.pow 2)
    apply AnalyticAt.sub (hh.add analyticAt_const)
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
  exact (analyticAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt x hx)
    (coordinate_deriv_ne_zero x hx0 hx)).mp hcomp

theorem nativeTransform_analytic_iff (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : x/(action : ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ (nativeTransform u) x ↔ AnalyticAt ℂ u (coordinate x) :=
  ⟨nativeTransform_analytic_recovers u x hx0 hx,nativeTransform_analyticAt u x hx0 hx⟩

theorem nativeTransform_congr_germ {u v : ℂ → ℂ} {x : ℂ}
    (hx : x/(action : ℂ)∈Complex.slitPlane) (he : u =ᶠ[𝓝 (coordinate x)] v) :
    nativeTransform u =ᶠ[𝓝 x] nativeTransform v := by
  have hcomp := (coordinate_analyticAt x hx).continuousAt.tendsto.eventually he
  filter_upwards [hcomp] with z hz
  simp only [nativeTransform,hz]

end WP.Analysis.PainleveNativeActual
