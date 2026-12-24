import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSuccessive

/-! Testing the volume difference by the product of the moment and transverse cutoffs. -/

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

def difference (Q A : E → Alt d 2) (w : E → ℝ) (x : E) :=
  w x * (liouville (Q x + A x) - liouville (Q x))

theorem rim_test (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (D : I → Set E)
    {r : ℝ} (hr : 0 < r) (μ χ : I → E → ℝ)
    (ho : ∀ i, IsOpen (M i)) (hf : ∀ k, ∀ᵐ y, U.weight k y ≠ 0 → y ∈ M (U.chart k))
    (hμ : ∀ i, ∀ x ∈ D i, ContDiffAt ℝ 1 (μ i) x)
    (hR : ∀ i, ∀ x ∈ M i, x ∉ D i → ∀ᶠ y in 𝓝 x, r ≤ μ i y)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hc : ∀ i, ∀ x ∈ M i, flux (Q i x) (A i x) (η i x) (fderiv ℝ (χ i) x) = 0)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ s : ℝ, 0 < s →
      ∀ᶠ y in 𝓝 x, y ∈ M i → s < μ i y → χ i y = 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x) ∧
      μ (C.source e) x = μ (C.target e) (C.arrow e x)) :
    let Z := fun k => stripWeight (D (U.chart k)) (μ (U.chart k)) (χ (U.chart k))
      (U.weight k) (Q (U.chart k)) ((Q + A) (U.chart k)) (η (U.chart k))
    ∀ᶠ s in 𝓝[>] 0, (∑ k, ∫ y, deriv (rise s) (μ (U.chart k) y) * Z k y +
      rise s (μ (U.chart k) y) * (χ (U.chart k) y *
        difference (Q (U.chart k)) (A (U.chart k)) (U.weight k) y)) = 0 := by
  intro Z
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < r / 2 by positivity))]
    with s hs₁ hs₂
  change 0 < s at hs₁
  have hv : 2 * s ≤ r := by linarith [show s < _ from hs₂]
  have hb (i) (x) (hx : x ∈ M i) : (x ∈ D i ∧ ContDiffAt ℝ 1 (μ i) x) ∨
      (x ∉ D i ∧ ∀ᶠ y in 𝓝 x, r ≤ μ i y) := by
    by_cases h : x ∈ D i
    · exact Or.inl ⟨h, hμ i x h⟩
    exact Or.inr ⟨h, hR i x hx h⟩
  let g := fun i => rim (M i) (μ i) (χ i) s
  have hg (e x) (hx : x ∈ C.overlap e) (hm : x ∈ M (C.source e)) :
      g (C.source e) x = g (C.target e) (C.arrow e x) := by
    unfold g rim
    obtain ⟨h₁, h₂⟩ := hI e x hx hm
    rw [indicator_of_mem hm, indicator_of_mem ((he e x hx).mp hm), h₁, h₂]
  have h := (test_mass C U hex M he Q η A hq ha hQ hη hA g
    (fun i x hx => rim_smooth hs₁ hv ((ho i).mem_nhds hx) (hb i x hx) (hχ i x hx))
    (fun i x hx hn => rim_off hs₁ (hz i x hx hn s hs₁)) hg).2
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  filter_upwards [hf k] with y hy
  by_cases hw : U.weight k y = 0
  · have hh : Z k y = 0 := by
      by_cases hd : y ∈ D (U.chart k)
      · simp [Z, stripWeight, hd, hw]
      simp [Z, stripWeight, hd]
    simp only [difference, hw, hh, mul_zero, zero_mul, add_zero]
  have hm := hy hw
  have hm' := rim_normal hs₁ hv ((ho _).mem_nhds hm) (hb _ _ hm) (hχ _ _ hm)
    (Q (U.chart k)) (A (U.chart k)) (η (U.chart k)) (hc _ _ hm) (U.weight k)
  refine Eq.trans ?_ hm'.symm
  unfold difference
  rw [mul_left_comm (χ (U.chart k) y) (U.weight k y), ← mul_assoc (U.weight k y)]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
