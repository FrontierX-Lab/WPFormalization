import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakProportional

/-! Stokes comparison for successive changes of primitive on an open set. -/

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


def triangle (Q : Alt d 2) (η : Alt d 1) (A : Alt d 2)
    (β : Alt d 1) (B : Alt d 2) (ζ : E →L[ℝ] ℝ) :=
  flux Q (A + B) (η + β) ζ - flux Q A η ζ - flux (Q + A) B β ζ

private theorem sum_test {f g h : Fin N → E → ℝ}
    (hf : (∀ k, Integrable (f k)) ∧ (∑ k, ∫ x, f k x) = 0)
    (hg : (∀ k, Integrable (g k)) ∧ (∑ k, ∫ x, g k x) = 0)
    (hh : (∀ k, Integrable (h k)) ∧ (∑ k, ∫ x, h k x) = 0) :
    (∀ k, Integrable fun x => f k x - g k x - h k x) ∧
    (∑ k, ∫ x, f k x - g k x - h k x) = 0 := by
  refine ⟨fun k => ((hf.1 k).sub (hg.1 k)).sub (hh.1 k), ?_⟩
  have he (k) : (∫ x, f k x - g k x - h k x) =
      (∫ x, f k x) - (∫ x, g k x) - ∫ x, h k x := by
    have hi : Integrable (fun x => f k x - g k x) := (hf.1 k).sub (hg.1 k)
    rw [integral_sub hi (hh.1 k), integral_sub (hf.1 k) (hg.1 k)]
  simp only [he, Finset.sum_sub_distrib, hf.2, hg.2, hh.2, sub_zero]

theorem flux_triangle (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (β : I → E → Alt d 1) (B : I → E → Alt d 2)
    (hb : ∀ i, ∀ x ∈ M i, Differentials (β i) (B i) x)
    (hβ : CompatibleOn C M β) (hB : CompatibleOn C M B)
    (χ : I → E → ℝ)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → χ i =ᶠ[𝓝 x] 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x)) :
    let f := fun k x => U.weight k x * triangle (Q (U.chart k) x) (η (U.chart k) x)
      (A (U.chart k) x) (β (U.chart k) x) (B (U.chart k) x) (fderiv ℝ (χ (U.chart k)) x)
    (∀ k, Integrable (f k)) ∧ (∑ k, ∫ x, f k x) = 0 := by
  intro f
  have hqa : CompatibleOn C M (Q + A) := by
    intro e x hx hm
    simp only [Pi.add_apply, hQ e x hx hm, hA e x hx hm]
    rfl
  have hηβ : CompatibleOn C M (η + β) := by
    intro e x hx hm
    simp only [Pi.add_apply, hη e x hx hm, hβ e x hx hm]
    rfl
  have hab : CompatibleOn C M (A + B) := by
    intro e x hx hm
    simp only [Pi.add_apply, hA e x hx hm, hB e x hx hm]
    rfl
  have ht := test_mass C U hu M he Q (η + β) (A + B) hq
    (fun i x hx => (ha i x hx).add (hb i x hx)) hQ hηβ hab χ hχ hz hI
  have hs := test_mass C U hu M he Q η A hq ha hQ hη hA χ hχ hz hI
  have hj := test_mass C U hu M he (Q + A) β B
    (fun i x hx => by simpa using (hq i x hx).add (ha i x hx).closed)
    hb hqa hβ hB χ hχ hz hI
  have hf : f = fun k x => U.weight k x * normal (Q (U.chart k))
      ((η + β) (U.chart k)) ((A + B) (U.chart k)) (χ (U.chart k)) x -
      U.weight k x * normal (Q (U.chart k)) (η (U.chart k)) (A (U.chart k)) (χ (U.chart k)) x -
      U.weight k x * normal ((Q + A) (U.chart k)) (β (U.chart k))
        (B (U.chart k)) (χ (U.chart k)) x := by
    funext k x
    simp only [f, triangle, normal, Pi.add_apply, add_assoc]
    ring
  rw [hf]
  exact sum_test ht hs hj

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
