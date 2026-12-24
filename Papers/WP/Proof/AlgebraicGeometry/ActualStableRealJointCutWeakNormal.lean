import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakFlux

/-! Cutting the primitive produces one shell term in any complex dimension. -/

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

def normal (Q : E → Alt d 2) (η : E → Alt d 1) (A : E → Alt d 2)
    (χ : E → ℝ) (x : E) :=
  flux (Q x) (A x) (η x) (fderiv ℝ χ x) + χ x * (liouville (Q x + A x) - liouville (Q x))

theorem test_mass (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (χ : I → E → ℝ)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → χ i =ᶠ[𝓝 x] 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x)) :
    (∀ k, Integrable (fun y => U.weight k y *
      normal (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) (χ (U.chart k)) y)) ∧
    (∑ k, ∫ y, U.weight k y *
      normal (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) (χ (U.chart k)) y) = 0 := by
  cases d with
  | zero =>
    have h (i : I) (x : RealModel 0) : normal (Q i) (η i) (A i) (χ i) x = 0 := by
      simp [normal, flux, liouville, power]
    simp only [h, mul_zero, integral_zero, Finset.sum_const_zero]
    exact ⟨fun _ => integrable_zero _ _ _, trivial⟩
  | succ j =>
    let P := fun i x => transgress (Q i x) (A i x) (η i x) j
    let R := fun i x => power (Q i x + A i x) (j + 1) - power (Q i x) (j + 1)
    let D := fun i x => χ i x • P i x
    let B := fun i => tested (χ i) (P i) (R i)
    have ht (i) (x) (hx : x ∈ C.chart i) : Differentials (D i) (B i) x := by
      by_cases hs : x ∈ M i
      · exact ((hq i x hs).transgression (ha i x hs) j).smul (hχ i x hs)
      apply Differentials.zero.congr
      · filter_upwards [hz i x hx hs] with y hy
        simp only [D, hy, Pi.zero_apply, zero_smul]
      filter_upwards [(hz i x hx hs).eventually_nhds] with y hy
      exact tested_off (notMem_tsupport_iff_eventuallyEq.mpr hy)
    have hp : Compatible C D := by
      intro e x hx
      unfold D P
      by_cases hs : x ∈ M (C.source e)
      · rw [hI e x hx hs, hQ e x hx hs, hη e x hx hs, hA e x hx hs, transgress_pullback]
        rfl
      rw [(hz _ _ (C.overlapSub e hx) hs).self_of_nhds,
        (hz _ _ (C.mapsTo e hx) (mt (he e x hx).mpr hs)).self_of_nhds,
        Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul]
      rfl
    have heq (k) (y) : U.weight k y *
        normal (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) (χ (U.chart k)) y =
        U.weight k y * B (U.chart k) y (Pi.basisFun ℝ (Fin (2 * j + 1 + 1))) /
          (j + 1).factorial := by
      rw [mul_div_assoc, normal, ← flux_test]
    simp only [heq]
    constructor
    · intro k
      have hT : Test (d := j + 1) (U.weight k) (C.chart (U.chart k)) :=
        ⟨U.smooth k, U.compact k, U.inside k⟩
      exact (weighted_alt hT (fun _ hy => (ht _ _ hy).2.1)
        (Pi.basisFun ℝ (Fin (2 * j + 1 + 1)))).div_const _
    simp only [integral_div, ← Finset.sum_div, stokes C D B ht hp U hu, zero_div]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
