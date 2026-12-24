import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakDense

/-! Cutoff directions may be tested on any dense set of regular points. -/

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
structure DenseTransverse (C : OpenSmoothChartArrows I J E) (M D : I → Set E)
    (Q A T : I → E → Alt d 2) (η θ : I → E → Alt d 1)
    (μ : I → E → ℝ) (χ : ℕ → I → E → ℝ) : Prop where
  regular : ∀ j i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ j i) x ∧ ‖χ j i x‖ ≤ 1
  limit : ∀ i, ∀ x ∈ M i, Tendsto (fun j => χ j i x) atTop (𝓝 1)
  invariant : ∀ j e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ j (C.source e) x = χ j (C.target e) (C.arrow e x)
  support : ∀ j i, ∀ x ∈ C.chart i, x ∉ M i → ∀ s : ℝ, 0 < s →
    ∀ᶠ y in 𝓝 x, y ∈ M i → s < μ i y → χ j i y = 0
  outer : ∀ j i, ∀ x ∈ M i, ∃ᶠ y in 𝓝 x, η i y = 0 ∨
    fderiv ℝ (χ j i) y ∈ Submodule.span ℝ (otherNormals (Q i y) ((Q + A) i y) 0 (η i y) 0)
  inner : ∀ j i, ∀ x ∈ D i, ∃ᶠ y in 𝓝 x, fderiv ℝ (χ j i) y ∈
    Submodule.span ℝ (otherNormals (Q i y) ((Q + A) i y) (T i y) (θ i y) (fderiv ℝ (μ i) y))

variable {C : OpenSmoothChartArrows I J (RealModel d)} {M D : I → Set (RealModel d)}
    {Q A T : I → (RealModel d) → Alt d 2} {η θ : I → (RealModel d) → Alt d 1}
    {μ : I → (RealModel d) → ℝ} {χ : ℕ → I → (RealModel d) → ℝ}
    (h : DenseTransverse C M D Q A T η θ μ χ)


include h in
theorem DenseTransverse.outer_flux (j i) (x) (hx : x ∈ M i)
    (hq : Differentials (Q i) 0 x) (ha : Differentials (η i) (A i) x) :
    flux (Q i x) (A i x) (η i x) (fderiv ℝ (χ j i) x) = 0 := by
  have hb : Differentials (Q i + A i) 0 x := by simpa using hq.add ha.closed
  have hc := boundary_continuous hq hb ha ((h.regular j i x hx).1.continuousAt_fderiv
    one_ne_zero)
  simp only [boundaryFlux, Pi.add_apply, add_sub_cancel_left] at hc
  refine frequent_eq hc continuousAt_const ((h.outer j i x hx).mono ?_)
  intro y hy
  rcases hy with hy | hy
  · rw [hy]
    have ht := flux_sub (Q i y) (A i y) 0 0 (fderiv ℝ (χ j i) y) 1
    simpa only [smul_zero, sub_zero, one_mul, sub_self] using ht
  simpa only [boundaryFlux, Pi.add_apply, add_sub_cancel_left] using
    boundary_annihilate _ _ _ _ hy

include h in
theorem DenseTransverse.inner_flux (j : ℕ) (t : ℝ) (i) (x)
    (hx : x ∈ D i) (hm : x ∈ M i)
    (hq : Differentials (Q i) 0 x) (ha : Differentials (η i) (A i) x)
    (ht : Differentials (θ i) (T i) x) (hu : ContDiffAt ℝ 1 (μ i) x) :
    boundaryFlux (frozen (Q i) (T i) (θ i) (μ i) t x) ((Q + A) i x) (θ i x)
      (fderiv ℝ (χ j i) x) = 0 := by
  have hb : Differentials (Q i + A i) 0 x := by simpa using hq.add ha.closed
  have hc := boundary_continuous (level_closed hq ht hu t) hb ht
    ((h.regular j i x hm).1.continuousAt_fderiv one_ne_zero)
  exact frequent_eq hc continuousAt_const ((h.inner j i x hx).mono fun y hy =>
    level_annihilate _ _ _ _ _ _ _ _ hy)
include h in
theorem DenseTransverse.strip {r : ℝ} (hs : ∀ i, D i ⊆ M i)
    (hR : ∀ i, ∀ x ∈ M i, x ∉ D i → ∀ᶠ y in 𝓝 x, r ≤ μ i y)
    (j i) (x) (hx : x ∈ C.chart i) (hn : x ∉ D i) (u v : ℝ) (hu : 0 < u) (hv : v < r) :
    ∀ᶠ y in 𝓝 x, y ∈ D i → μ i y ∈ Ioo u v → χ j i y = 0 := by
  by_cases hm : x ∈ M i
  · filter_upwards [hR i x hm hn] with y hy _ hh
    exact False.elim (hy.not_gt (hh.2.trans hv))
  filter_upwards [h.support j i x hx hm u hu] with y hy hy' hh
  exact hy (hs i hy') hh.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
