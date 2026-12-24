import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakStrip

/-! The weighted moment pushforward annihilates every interior test derivative. -/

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

theorem horizontal_push (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (T : I → E → Alt d 2)
    (ho : ∀ i, IsOpen (M i))
    (hd : ∀ i, ∀ x ∈ M i, ∃ τ, τ ≠ 0 ∧
      (∀ v, Q i x ![τ, v] = 0) ∧ (∀ v, A i x ![τ, v] = 0) ∧
      (∀ v, T i x ![τ, v] = 0))
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (A i) 0 x)
    (ht : ∀ i, ∀ x ∈ M i, Differentials (η i) (T i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    {r : ℝ} (μ χ : I → E → ℝ)
    (hμ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (μ i) x)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hc : ∀ i, ∀ x ∈ M i, boundaryFlux (Q i x) (A i x) (η i x) (fderiv ℝ (χ i) x) = 0)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ u v, 0 < u → v < r →
      ∀ᶠ y in 𝓝 x, y ∈ M i → μ i y ∈ Ioo u v → χ i y = 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x) ∧
      μ (C.source e) x = μ (C.target e) (C.arrow e x)) :
    NullDerivative r (fun k => μ (U.chart k))
      (fun k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k)) (U.weight k)
        (Q (U.chart k)) (A (U.chart k)) (η (U.chart k))) := by
  intro f hf hs
  obtain ⟨u, v, hu, hv, hs⟩ := hs
  let p := fun i => (M i).indicator (fun y => f (μ i y) * χ i y)
  have hp (i) (x) (hx : x ∈ M i) : ContDiffAt ℝ 1 (p i) x := by
    refine ((hf.contDiffAt.comp x (hμ i x hx)).mul (hχ i x hx)).congr_of_eventuallyEq ?_
    filter_upwards [(ho i).eventually_mem hx] with y hy using indicator_of_mem hy _
  have h₀ (i) (x) (hx : x ∈ C.chart i) (hn : x ∉ M i) : p i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz i x hx hn u v hu hv] with y hy
    by_cases hm : y ∈ M i
    · rw [show p i = (M i).indicator (fun y => f (μ i y) * χ i y) from rfl, indicator_of_mem hm,
      Pi.zero_apply]
      by_cases hi : μ i y ∈ Ioo u v
      · rw [hy hm hi, mul_zero]
      rw [hs _ hi, zero_mul]
    exact indicator_of_notMem hm _
  have heq (k) (y) : deriv f (μ (U.chart k) y) *
      stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k)) (U.weight k)
        (Q (U.chart k)) (A (U.chart k)) (η (U.chart k)) y = U.weight k y *
      boundaryFlux (Q (U.chart k) y) (A (U.chart k) y) (η (U.chart k) y)
        (fderiv ℝ (p (U.chart k)) y) := by
    by_cases hy : y ∈ M (U.chart k)
    · unfold p
      rw [stripWeight, indicator_of_mem hy, level_rule ((ho _).mem_nhds hy) (hμ _ _ hy)
        (hχ _ _ hy) hf _ _ _ (hc _ _ hy)]
      ring
    rw [stripWeight, indicator_of_notMem hy, mul_zero]
    by_cases hw : U.weight k y = 0
    · rw [hw, zero_mul]
    have hh := U.inside k (subset_tsupport _ hw)
    rw [(h₀ _ _ hh hy).fderiv_eq, fderiv_zero, Pi.zero_apply, boundaryFlux, flux_zero, mul_zero]
  simp only [heq]
  refine horizontal_mass C U hex M he Q η A T ho hd hq ha ht hQ hη hA p hp h₀ ?_
  intro e x hx hm
  obtain ⟨h₁, h₂⟩ := hI e x hx hm
  unfold p
  rw [indicator_of_mem hm, indicator_of_mem ((he e x hx).mp hm), h₁, h₂]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
