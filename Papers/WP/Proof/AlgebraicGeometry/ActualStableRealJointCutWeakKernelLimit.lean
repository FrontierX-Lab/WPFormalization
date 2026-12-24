import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakDenseCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakMovingLimit

/-! Endpoint contribution to the inner cutoff and its evaluation on a fixed strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}
theorem kernel_inner_limit (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (θ : I → E → Alt d 1) (A : I → E → Alt d 2)
    (T : I → E → Alt d 2) (η : I → E → Alt d 1) (p : ℝ → ℝ)
    {r : ℝ} (μ χ : I → E → ℝ)
    (ho : ∀ i, IsOpen (M i))
    (hd : ∀ t i, ∀ x ∈ M i, ∃ τ, τ ≠ 0 ∧
      Kernel (frozen (Q i) (T i) (θ i) (μ i) t x) (A i x) (T i x) τ)
    (hv : ∀ i, ∀ x ∈ M i,
      boundaryFlux (Q i x) (A i x) (η i x) (fderiv ℝ (μ i) x) =
        p (μ i x) * boundaryFlux (Q i x) (A i x) (θ i x) (fderiv ℝ (μ i) x))
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (A i) 0 x)
    (ht : ∀ i, ∀ x ∈ M i, Differentials (θ i) (T i) x)
    (hQ : CompatibleOn C M Q) (hθ : CompatibleOn C M θ) (hA : CompatibleOn C M A)
    (hT : CompatibleOn C M T)
    (hμ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (μ i) x)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hc : ∀ t i, ∀ x ∈ M i, boundaryFlux (frozen (Q i) (T i) (θ i) (μ i) t x)
      (A i x) (θ i x) (fderiv ℝ (χ i) x) = 0)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ u v, 0 < u → v < r →
      ∀ᶠ y in 𝓝 x, y ∈ M i → μ i y ∈ Ioo u v → χ i y = 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x) ∧
      μ (C.source e) x = μ (C.target e) (C.arrow e x))
    (hr : 0 < r) (hm : ∀ k, Measurable (μ (U.chart k)))
    (hp : Continuous p) :
    let Z := fun k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k))
      (U.weight k) (Q (U.chart k)) (A (U.chart k)) (η (U.chart k))
    let F := fun t k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k)) (U.weight k)
      (frozen (Q (U.chart k)) (T (U.chart k)) (θ (U.chart k)) (μ (U.chart k)) t)
      (A (U.chart k)) (θ (U.chart k))
    (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable (fun y => deriv (rise s) (μ (U.chart k) y) * Z k y)) ∧
    Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ (U.chart k) y) * Z k y)
      (𝓝[>] 0) (𝓝 (p 0 * stripMass r (fun k => μ (U.chart k)) (F 0))) ∧
    ∀ f : ℝ → ℝ, Continuous f → OnStrip r f → (∫ t, f t) = 1 →
    (∀ k, Integrable (fun y => f (μ (U.chart k) y) * F 0 k y)) ∧
    (∑ k, ∫ y, f (μ (U.chart k) y) * F 0 k y) = stripMass r (fun k => μ (U.chart k)) (F 0) := by
  intro Z F
  have h₁ (t) : NullDerivative r (fun k => μ (U.chart k)) (F t) := by
    let D := fun i => frozen (Q i) (T i) (θ i) (μ i) t
    refine horizontal_push C U hex M he D θ A T ho (hd t)
      (fun i x hx => level_closed (hq _ _ hx) (ht _ _ hx) (hμ _ _ hx) t)
      ha ht ?_ hθ hA μ χ hμ hχ (hc t) hz hI
    intro e x hx hm
    have hf : μ (C.source e) =ᶠ[𝓝 x] μ (C.target e) ∘ C.arrow e := by
      filter_upwards [(C.overlapOpen e).eventually_mem hx, (ho _).eventually_mem hm] with
        y hy hy' using (hI e y hy hy').2
    have hg := (hμ _ _ ((he e x hx).mp hm)).differentiableAt one_ne_zero
    have hj := ((C.smooth e).contDiffAt ((C.overlapOpen e).mem_nhds hx)).differentiableAt
      (by simp)
    unfold D frozen
    rw [hf.fderiv_eq, fderiv_comp x hg hj, (hI _ _ hx hm).2, hQ _ _ hx hm, hT _ _ hx hm,
      hθ _ _ hx hm, level_change]
  have h₂ (k y) : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, F t k y = q.eval t := by
    by_cases hy : y ∈ M (U.chart k)
    · simp only [F, stripWeight, indicator_of_mem hy, frozen]
      exact level_polynomial _ _ _ _ _ _ _
    refine ⟨0, by simp, fun _ => ?_⟩
    simp only [F, stripWeight, indicator_of_notMem hy, Polynomial.eval_zero]
  have h₃ (k y) : Z k y = p (μ (U.chart k) y) * F (μ (U.chart k) y) k y := by
    by_cases hy : y ∈ M (U.chart k)
    · simp only [F, Z, stripWeight, indicator_of_mem hy, frozen, level_boundary]
      rw [hv _ _ hy, mul_left_comm]
    simp only [F, Z, stripWeight, indicator_of_notMem hy, mul_zero]
  simp only [h₃]
  obtain ⟨hi,hl⟩ := moving_limit hr hm F h₁ h₂ hp
  exact ⟨hi,hl,fun _ hf hs hu => (h₁ 0).strip_test hm hr hf hs hu⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
