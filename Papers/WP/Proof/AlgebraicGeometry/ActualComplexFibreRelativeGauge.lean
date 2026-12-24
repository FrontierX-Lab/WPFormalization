import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHessian
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSymbolLogCurvature

/-! Taking out the logarithm of a holomorphic nonzero factor does not
affect the Hessian of the local fibre energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open WP.Geometry.Cohomology

variable {d : ℕ} {p : Model d} {f g : Model d → ℝ} {c : Model d → ℂ}

theorem gauge (hf : ContDiffAt ℝ ∞ f p) (hc : AnalyticAt ℂ c p) (hn : c p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, g y = f y + Real.log (Complex.normSq (c y))) (u v : Model d) :
    hessian (Hermitian.J d) g u v p = hessian (Hermitian.J d) f u v p := by
  have hs : ContDiffAt ℝ ∞ c p := (hc.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y => Complex.normSq (c y)) p := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hs.norm_sq ℂ
  have hg : ContDiffAt ℝ ∞ g p :=
    (hf.add (hq.log (Complex.normSq_pos.mpr hn).ne')).congr_of_eventuallyEq he
  let G := fun y => Real.exp (g y)
  let F := fun y => Real.exp (f y)
  have ha := hs.continuousAt.eventually_ne hn
  have hr : ∀ᶠ y in 𝓝 p, G y = Complex.normSq (c y) * F y := by
    filter_upwards [he, ha] with y hy hny
    simp only [G, F, hy, Real.exp_add, Real.exp_log (Complex.normSq_pos.mpr hny), mul_comm]
  have h : Hermitian.form G =ᶠ[𝓝 p] fun y => Hermitian.form F y + complexLineGaugeForm c y := by
    filter_upwards [eventually_eventually_nhds.mpr hr, ha, hc.eventually_analyticAt,
      (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy hcy hny hfy
    have ht := Hermitian.change (h := G) (k := F) (f := id) differentiableAt_id
      hny.differentiableAt hcy (hfy.exp.differentiableAt (by simp)) (Real.exp_pos _) hy
    rw [ht, fderiv_id]
    rfl
  have hm := Hermitian.smooth hf.exp (Real.exp_pos _)
  have hγ := (contDiffAt_complexLineGaugeForm hs hn).differentiableAt (by simp)
  have heq : realLineChernForm (Hermitian.form G) p = realLineChernForm (Hermitian.form F) p := by
    unfold realLineChernForm
    rw [h.extDeriv_eq, extDeriv_fun_add (hm.differentiableAt (by simp)) hγ,
      extDeriv_complexLineGaugeForm_eq_zero _ (hs.of_le (by simp)) hn, add_zero]
  unfold F G at heq
  rw [exp_curvature hg, exp_curvature hf] at heq
  exact (dc_two _ hg u v).symm.trans
    ((congrArg (fun L => L ![u, v]) heq).trans (dc_two _ hf u v))

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
