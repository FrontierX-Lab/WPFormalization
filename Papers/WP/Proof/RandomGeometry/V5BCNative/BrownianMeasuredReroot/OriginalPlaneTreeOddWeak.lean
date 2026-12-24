import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddGaussian
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityWeakLimit
import Batteries.Tactic.OpenPrivate

/-! Tightness and convergence of scalar observations identify the original Wiener bridge law. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set WithLp
open scoped unitInterval Topology BoundedContinuousFunction

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

open private Test evaluate test_separates from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityWeakLimit

private theorem continuous_sample {k : ℕ} (t : Fin k → I) :
    Continuous (actualMarkedBridgeArityEvaluation t) :=
  continuous_actualMarkedBridgeArityEvaluation.comp (continuous_const.prodMk continuous_id)

private theorem char_sample {k : ℕ} (t : Fin k → I) (c : EuclideanSpace ℝ (Fin k))
    (p : ProbabilityMeasure C(I, ℝ)) :
    charFun (p.map (actualMarkedBridgeArityEvaluation t) :
      Measure (EuclideanSpace ℝ (Fin k))) c =
    ∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I) ∂(p : Measure C(I, ℝ)) := by
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_sample t).measurable.aemeasurable]
  · simp [PiLp.inner_apply, actualMarkedBridgeArityEvaluation]
  exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
    Complex.exp (↑(inner ℝ x c) * Complex.I))).aestronglyMeasurable

private theorem eval_sample {k : ℕ} (t : Fin k → I)
    (p : ProbabilityMeasure C(I, ℝ)) (f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    (∫ y, f y ∂(p.map (actualMarkedBridgeArityEvaluation t) :
      Measure (EuclideanSpace ℝ (Fin k)))) =
    ∫ x, f (actualMarkedBridgeArityEvaluation t x) ∂(p : Measure C(I, ℝ)) := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_sample t).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

theorem tendsto_of_linear_char (p : ℕ → ProbabilityMeasure C(I, ℝ))
    (ht : IsTightMeasureSet (range (fun m => (p m : Measure C(I, ℝ)))))
    (h : ∀ (k : ℕ) (t : Fin k → I) (c : Fin k → ℝ),
      Tendsto (fun m => ∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
        ∂(p m : Measure C(I, ℝ))) atTop
        (𝓝 (Complex.exp (((-(actualBCMarkedProjectionVariance (1, 0) *
          (∑ i, ∑ j, c i * c j * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ)))) /
            2 : ℝ) : ℂ))))) :
    Tendsto p atTop (𝓝 (actualMarkedBridgeWienerLaw 0)) := by
  have hgrid (k : ℕ) (t : Fin k → I) :
      Tendsto (fun n => (p n).map (actualMarkedBridgeArityEvaluation t)) atTop
        (𝓝 ((actualMarkedBridgeWienerLaw 0).map (actualMarkedBridgeArityEvaluation t))) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro c
    simp_rw [char_sample, wiener_linear_char]
    exact h k t c
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ ht test_separates
  intro g hg
  obtain ⟨s, f, rfl⟩ := hg
  let i := s.orderIsoOfFin rfl
  let t : Fin s.card → I := fun j => actualMarkedBridgeIncludeTime (i j)
  let P : C(EuclideanSpace ℝ (Fin s.card), (s → ℝ)) :=
    ⟨fun x j => x (i.symm j),
      continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin s.card => ℝ) (i.symm j)⟩
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ |>.1
    (hgrid s.card t) (f.compContinuous P)
  have hread (x : C(I, ℝ)) :
      P (actualMarkedBridgeArityEvaluation t x) = evaluate s x := by
    funext j
    change x (actualMarkedBridgeIncludeTime (i (i.symm j))) = x (actualMarkedBridgeIncludeTime j)
    rw [i.apply_symm_apply]
  simp_rw [eval_sample] at htest
  simpa only [BoundedContinuousFunction.compContinuous_apply, hread] using htest

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
