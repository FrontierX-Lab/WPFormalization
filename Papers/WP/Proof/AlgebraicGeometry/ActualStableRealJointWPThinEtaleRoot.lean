import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAffineEtaleLift

/-! Uniform choice of a simple root on the coefficient space itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

variable {R S : Type} [CommRing R] [CommRing S]

scoped instance point_topology : TopologicalSpace (R →+* ℂ) :=
  TopologicalSpace.induced (fun t : R →+* ℂ => fun r => t r) inferInstance

theorem tendsto_eval {I : Type} {L : Filter I} {a : I → R →+* ℂ} {w : R →+* ℂ} :
    Tendsto a L (𝓝 w) ↔ ∀ r, Tendsto (fun t => a t r) L (𝓝 (w r)) := by
  rw [show 𝓝 w = comap (fun t : R →+* ℂ => fun r => t r) (𝓝 (fun r => w r)) from
    nhds_induced (fun t : R →+* ℂ => fun r => t r) w,tendsto_comap_iff,tendsto_pi_nhds]
  rfl

theorem continuous_eval (r : R) : Continuous (fun t : R →+* ℂ => t r) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_eval.mp tendsto_id r

variable (P : R[X])
set_option quotPrecheck false
local notation "E" => ↥P.support → ℂ

def coeffPoint (a : R →+* ℂ) : E := fun i => a (P.coeff i.val)
def equation (q : (E) × ℂ) := ∑ i : ↥P.support, q.1 i * q.2 ^ i.val

theorem equation_eval (a : R →+* ℂ) (z : ℂ) :
    equation P (coeffPoint P a,z) = P.eval₂ a z := by
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  exact Finset.sum_attach P.support (fun i => a (P.coeff i) * z ^ i)

theorem root {a : R →+* ℂ} {w : ℂ} (hw : P.eval₂ a w = 0)
    (hd : P.derivative.eval₂ a w ≠ 0) :
    ∃ u : (R →+* ℂ) → ℂ, u a = w ∧
      (∀ᶠ t in 𝓝 a, ContinuousAt u t ∧ P.eval₂ t (u t) = 0) ∧
      ∀ᶠ q : (R →+* ℂ) × ℂ in 𝓝 (a,w), P.eval₂ q.1 q.2 = 0 ↔ u q.1 = q.2 := by
  let x := coeffPoint P a
  have hF : AnalyticAt ℂ (equation P) (x,w) := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (((ContinuousLinearMap.proj i : (E) →L[ℂ] ℂ).analyticAt _).comp
      analyticAt_fst).mul (analyticAt_snd.pow _)
  have hD : HasDerivAt (fun y => equation P (x,y)) (P.derivative.eval₂ a w) w := by
    simp only [x,equation_eval]
    simpa only [derivative_map,eval_map] using (P.map a).hasDerivAt w
  have hI : (fderiv ℂ (equation P) (x,w) ∘L ContinuousLinearMap.inr ℂ (E) ℂ).IsInvertible := by
    apply WP.Analysis.complex_clm_isInvertible_of_apply_one_ne_zero
    have h := (hF.differentiableAt.hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) x w)).hasDerivAt
    exact (h.unique hD).symm ▸ hd
  obtain ⟨u,hu,he,hsol,huniq,_⟩ :=
    WP.Analysis.exists_analytic_implicit_scalar (equation P) (x,w) hF hI
  have h₀ : equation P (x,w) = 0 := (equation_eval P a w).trans hw
  rw [h₀] at hsol huniq
  have hc : Continuous (coeffPoint P) :=
    continuous_pi fun i => continuous_eval (P.coeff i.val)
  refine ⟨u ∘ coeffPoint P,he,?_,?_⟩
  · filter_upwards [(hc.tendsto a).eventually (hu.eventually_analyticAt.and hsol)]
      with t ht
    exact ⟨ht.1.continuousAt.comp hc.continuousAt,(equation_eval P _ _).symm.trans ht.2⟩
  · have hh := (hc.comp (continuous_fst (Y := ℂ))).prodMk continuous_snd
    filter_upwards [(hh.tendsto (a,w)).eventually huniq] with q hq
    rw [← equation_eval P]
    exact hq

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
