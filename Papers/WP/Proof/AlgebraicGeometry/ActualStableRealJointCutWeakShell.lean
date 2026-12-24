import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakLimit

/-! Only signed normal flux remains after exhausting the smooth locus. -/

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

def shell (M : Set E) (H : E → ℝ) (Q : E → Alt d 2) (η : E → Alt d 1)
    (A : E → Alt d 2) (j : ℕ) (x : E) :=
  flux (Q x) (A x) (η x) (fderiv ℝ (gate M H j) x)

theorem shell_limit (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (ho : ∀ i, IsOpen (M i))
    (hf : ∀ k, ∀ᵐ y, U.weight k y ≠ 0 → y ∈ M (U.chart k))
    (H : I → E → ℝ) (hh : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (H i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ t : ℝ, ∀ᶠ y in 𝓝 x, y ∈ M i → t ≤ H i y)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      H (C.source e) x = H (C.target e) (C.arrow e x))
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x)))
    (hj : ∀ k, Integrable (fun x =>
      U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x))) :
    (∀ k j, Integrable (fun x => U.weight k x *
      shell (M (U.chart k)) (H (U.chart k)) (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) j x)) ∧
    Tendsto (fun j => ∑ k, ∫ x, U.weight k x *
      shell (M (U.chart k)) (H (U.chart k)) (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) j x)
      atTop (𝓝 ((∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x)) -
        ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x))) := by
  let χ := fun j i => gate (M i) (H i) j
  let F := fun k x => U.weight k x * liouville (Q (U.chart k) x) -
    U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)
  let D := fun j k x => U.weight k x *
    normal (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) (χ j (U.chart k)) x
  have h₁ (j) : (∀ k, Integrable (D j k)) ∧ (∑ k, ∫ x, D j k x) = 0 := by
    refine test_mass C U hu M he Q η A hq ha hQ hη hA (χ j)
      (fun i x hx => gate_smooth ((ho i).mem_nhds hx) (hh i x hx) j)
      (fun i x hx hn => gate_off (hz i x hx hn) j) ?_
    intro e x hx hs
    simp only [χ, gate, indicator_of_mem hs, indicator_of_mem ((he e x hx).mp hs),
      hI e x hx hs]
  have h₂ (k) : (∀ j, Integrable (fun x => χ j (U.chart k) x * F k x)) ∧
      Tendsto (fun j => ∫ x, χ j (U.chart k) x * F k x) atTop (𝓝 (∫ x, F k x)) := by
    refine gate_limit (ho _) (hh _) ?_ ((hi k).sub (hj k))
    filter_upwards [hf k] with x hx hz'
    exact hx (fun ha' => hz' (by simp [F, ha']))
  have h₃ (k j) (x) : U.weight k x *
      shell (M (U.chart k)) (H (U.chart k)) (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) j x =
      D j k x + χ j (U.chart k) x * F k x := by
    unfold D normal F shell χ
    ring
  simp only [h₃]
  refine ⟨fun k j => ((h₁ j).1 k).add ((h₂ k).1 j), ?_⟩
  have h₄ (k) : (∫ x, F k x) = (∫ x, U.weight k x * liouville (Q (U.chart k) x)) -
      ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x) :=
    integral_sub (hi k) (hj k)
  have h₅ (j k) := integral_add ((h₁ j).1 k) ((h₂ k).1 j)
  simp only [h₅, Finset.sum_add_distrib, fun j => (h₁ j).2, zero_add]
  rw [← Finset.sum_sub_distrib]
  apply tendsto_finsetSum
  intro k _
  rw [← h₄]
  exact (h₂ k).2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
