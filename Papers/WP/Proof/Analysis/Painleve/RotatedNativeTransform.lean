import Papers.WP.Proof.Analysis.Painleve.RotatedNativeCoordinate

noncomputable section
namespace WP.Analysis.PainleveRotatedNative
open Complex Filter
open scoped Topology

variable {b : ℂ}

/-- The exact original dependent-variable transformation, now for any actual
complex function rather than a not-yet-constructed GIKM package. -/
def nativeTransform (b : ℂ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  u ((coordinate b) x)/(fifthRoot b) x^2-1+4/(25*x^2)

theorem nativeTransform_reconstruct (u : ℂ → ℂ) (x : ℂ) :
    ((nativeTransform b) u x+1-4/(25*x^2))*(fifthRoot b) x^2=u ((coordinate b) x) := by
  unfold nativeTransform
  field_simp [fifthRoot_ne_zero x]
  ring

theorem nativeTransform_analyticAt (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane) (hu : AnalyticAt ℂ u ((coordinate b) x)) :
    AnalyticAt ℂ ((nativeTransform b) u) x := by
  have hq := fifthRoot_analyticAt x hx
  exact (((hu.comp (coordinate_analyticAt x hx)).div (hq.pow 2)
    (pow_ne_zero 2 (fifthRoot_ne_zero x))).sub analyticAt_const).add
      (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)))

/-- Regularity of the transformed function recovers actual regularity of u;
a totalized pole value cannot be mistaken for an analytic solution point. -/
theorem nativeTransform_analytic_recovers (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane) (hh : AnalyticAt ℂ ((nativeTransform b) u) x) :
    AnalyticAt ℂ u ((coordinate b) x) := by
  have hq := fifthRoot_analyticAt x hx
  have heq : (fun z => u ((coordinate b) z))=
      (fun z => ((nativeTransform b) u z+1-4/(25*z^2))*(fifthRoot b) z^2) := by
    funext z
    exact (nativeTransform_reconstruct u z).symm
  have hcomp : AnalyticAt ℂ (fun z => u ((coordinate b) z)) x := by
    rw [heq]
    apply AnalyticAt.mul _ (hq.pow 2)
    apply AnalyticAt.sub (hh.add analyticAt_const)
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
  exact (analyticAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt x hx)
    (coordinate_deriv_ne_zero x hx0 hx)).mp hcomp

theorem nativeTransform_analytic_iff (u : ℂ → ℂ) (x : ℂ) (hx0 : x≠0)
    (hx : (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane) :
    AnalyticAt ℂ ((nativeTransform b) u) x ↔ AnalyticAt ℂ u ((coordinate b) x) :=
  ⟨nativeTransform_analytic_recovers u x hx0 hx,nativeTransform_analyticAt u x hx0 hx⟩

theorem nativeTransform_congr_germ {u v : ℂ → ℂ} {x : ℂ}
    (hx : (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane) (he : u =ᶠ[𝓝 ((coordinate b) x)] v) :
    (nativeTransform b) u =ᶠ[𝓝 x] (nativeTransform b) v := by
  have hcomp := (coordinate_analyticAt x hx).continuousAt.tendsto.eventually he
  filter_upwards [hcomp] with z hz
  simp only [nativeTransform,hz]

end WP.Analysis.PainleveRotatedNative
