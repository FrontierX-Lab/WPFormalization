import Papers.WP.Proof.Analysis.AnalyticImplicitScalar
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Etale.StandardEtale

/-! Local analytic choice and uniqueness of a simple polynomial root with
holomorphically varying ring-valued coefficients. -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {R : Type*} [CommRing R] {a : E → R →+* ℂ} {x : E}

theorem analytic_eval₂ (ha : ∀ r, AnalyticAt ℂ (fun z => a z r) x)
    {u : E → ℂ} (hu : AnalyticAt ℂ u x) (P : R[X]) :
    AnalyticAt ℂ (fun z => P.eval₂ (a z) (u z)) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n r =>
    simp only [eval₂_monomial]
    exact (ha r).mul (hu.pow n)

theorem simple_root [CompleteSpace E] (ha : ∀ r, AnalyticAt ℂ (fun z => a z r) x)
    {w : ℂ} (P : R[X]) (hw : P.eval₂ (a x) w = 0)
    (hd : P.derivative.eval₂ (a x) w ≠ 0) :
    ∃ u : E → ℂ, AnalyticAt ℂ u x ∧ u x = w ∧
      (∀ᶠ z in 𝓝 x, P.eval₂ (a z) (u z) = 0) ∧
      (∀ᶠ q : E × ℂ in 𝓝 (x, w), P.eval₂ (a q.1) q.2 = 0 ↔ u q.1 = q.2) := by
  let F : E × ℂ → ℂ := fun q => P.eval₂ (a q.1) q.2
  have hF : AnalyticAt ℂ F (x, w) :=
    analytic_eval₂ (a := fun q : E × ℂ => a q.1)
      (fun r => (ha r).comp (f := @Prod.fst E ℂ) (x := (x, w)) analyticAt_fst) analyticAt_snd P
  have hD : HasDerivAt (fun y => F (x, y)) (P.derivative.eval₂ (a x) w) w := by
    simpa only [derivative_map, eval_map] using (P.map (a x)).hasDerivAt w
  have hI : (fderiv ℂ F (x, w) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    apply WP.Analysis.complex_clm_isInvertible_of_apply_one_ne_zero
    have h := (hF.differentiableAt.hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) x w)).hasDerivAt
    exact (h.unique hD).symm ▸ hd
  obtain ⟨u, hu, he, hsol, huniq, _⟩ :=
    WP.Analysis.exists_analytic_implicit_scalar F (x, w) hF hI
  have hzero : F (x, w) = 0 := hw
  rw [hzero] at hsol huniq
  exact ⟨u, hu, he, hsol, huniq⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
