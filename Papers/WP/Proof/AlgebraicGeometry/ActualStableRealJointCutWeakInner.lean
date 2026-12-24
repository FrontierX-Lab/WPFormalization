import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakFamily

/-! The inner angular flux vanishes without an absolute bound on the horizontal curvature. -/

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

theorem inner_flux (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (θ : I → E → Alt d 1) (A : I → E → Alt d 2)
    (T : I → E → Alt d 2) (η : I → E → Alt d 1) (p : ℝ → ℝ)
    {r : ℝ} (μ χ : I → E → ℝ)
    (ho : ∀ i, IsOpen (M i))
    (hd : ∀ i, ∀ x ∈ M i, ∃ τ, θ i x ![τ] = 1 ∧ η i x ![τ] = p (μ i x) ∧
      (∀ v, Q i x ![τ, v] = -fderiv ℝ (μ i) x v) ∧ (∀ v, A i x ![τ, v] = 0) ∧
      (∀ v, T i x ![τ, v] = 0))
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
    (hp : Continuous p) (h₀ : p 0 = 0) :
    let Z := fun k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k))
      (U.weight k) (Q (U.chart k)) (A (U.chart k)) (η (U.chart k))
    (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable (fun y => deriv (rise s) (μ (U.chart k) y) * Z k y)) ∧
    Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ (U.chart k) y) * Z k y)
      (𝓝[>] 0) (𝓝 0) := by
  intro Z
  let F := fun t k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k)) (U.weight k)
    (frozen (Q (U.chart k)) (T (U.chart k)) (θ (U.chart k)) (μ (U.chart k)) t)
    (A (U.chart k)) (θ (U.chart k))
  have h₁ (t) : NullDerivative r (fun k => μ (U.chart k)) (F t) := by
    refine frozen_push C U hex M he Q θ A T μ χ ho ?_ hq ha ht hQ hθ hA hT hμ hχ hc hz hI t
    intro i x hx
    obtain ⟨τ, hτ, _, h⟩ := hd i x hx
    exact ⟨τ, hτ, h⟩
  have h₂ (k y) : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, F t k y = q.eval t := by
    by_cases hy : y ∈ M (U.chart k)
    · simp only [F, stripWeight, indicator_of_mem hy, frozen]
      exact level_polynomial _ _ _ _ _ _ _
    refine ⟨0, by simp, fun _ => ?_⟩
    simp only [F, stripWeight, indicator_of_notMem hy, Polynomial.eval_zero]
  have h₃ (k y) : Z k y = p (μ (U.chart k) y) * F (μ (U.chart k) y) k y := by
    by_cases hy : y ∈ M (U.chart k)
    · obtain ⟨τ, hτ, hη, hq', ha', _⟩ := hd _ _ hy
      let i := U.chart k
      have hu : fderiv ℝ (μ i) y τ = 0 := by
        have h := swap_pair (Q i y) τ τ
        change ∀ v, Q i y ![τ, v] = -fderiv ℝ (μ i) y v at hq'
        rw [hq'] at h
        linarith
      have heq : boundaryFlux (Q i y) (A i y) (η i y) (fderiv ℝ (μ i) y) =
          p (μ i y) * boundaryFlux (Q i y) (A i y) (θ i y) (fderiv ℝ (μ i) y) := by
        rw [boundaryFlux, flux_angular _ _ _ (θ i y) _ τ hτ hu, hη]
        · rfl
        · intro v hv
          rw [hq', hv, neg_zero]
        · intro v _
          rw [add_sub_cancel, ha']
      simp only [F, Z, stripWeight, indicator_of_mem hy, frozen, level_boundary]
      rw [heq, mul_left_comm]
    simp only [F, Z, stripWeight, indicator_of_notMem hy, mul_zero]
  simp only [h₃]
  exact moving_vanish hr hm F h₁ h₂ hp h₀

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
