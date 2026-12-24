import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularFirstVariation

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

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


theorem finite_average {n : ℕ} {I : Type} [Fintype I]
    (w : I → ℝ) (M : I → Fin n → E → ℝ)
    (h : ∀ i l, Integrable (M i l)) :
    (∀ l, Integrable (fun y => ∑ i, w i * M i l y)) ∧
    (∑ l, ∫ y, ∑ i, w i * M i l y) =
      ∑ i, w i * ∑ l, ∫ y, M i l y := by
  have hi (l : Fin n) (i : I) : Integrable (fun y => w i * M i l y) :=
    (h i l).const_mul _
  refine ⟨fun l => integrable_finsetSum _ (fun i _ => hi l i),?_⟩
  simp_rw [show ∀ l, (∫ y, ∑ i, w i * M i l y) = ∑ i, ∫ y, w i * M i l y from
    fun l => integral_finsetSum _ (fun i _ => hi l i)]
  simp_rw [integral_const_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem double_average {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (M : I → J → Fin n → E → ℝ)
    (h : ∀ i j l, Integrable (M i j l)) :
    (∀ l, Integrable (fun y => ∑ i, ∑ j, w i j * M i j l y)) ∧
    (∑ l, ∫ y, ∑ i, ∑ j, w i j * M i j l y) =
      ∑ i, ∑ j, w i j * ∑ l, ∫ y, M i j l y := by
  have ht (i : I) := finite_average (w i) (M i) (h i)
  have hs := finite_average (fun _ : I => (1 : ℝ))
    (fun i l y => ∑ j, w i j * M i j l y) (fun i => (ht i).1)
  simpa only [one_mul,fun i => (ht i).2] using hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
