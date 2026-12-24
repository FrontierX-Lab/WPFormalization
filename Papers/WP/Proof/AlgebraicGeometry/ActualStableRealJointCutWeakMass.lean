import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPull

/-! Exact perturbations preserve the top pairing, including continuous exterior data. -/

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

theorem mass (C : OpenSmoothChartArrows I J E) (U : TracePartition C N) (hu : U.Exchange U)
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ C.chart i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ C.chart i, Differentials (η i) (A i) x)
    (hQ : Compatible C Q) (hη : Compatible C η) (hA : Compatible C A) :
    (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
       ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x) := by
  cases d with
  | zero => simp only [liouville, power]
  | succ j =>
    let P := fun i x => transgress (Q i x) (A i x) (η i x) j
    let R := fun i x => power (Q i x + A i x) (j + 1) - power (Q i x) (j + 1)
    have hs := stokes C P R
      (fun i x hx => (hq i x hx).transgression (ha i x hx) j)
      (hQ.transgression hη hA j) U hu
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (show (∑ k, ∫ y,
      U.weight k y * R (U.chart k) y (Pi.basisFun ℝ (Fin (2 * j + 1 + 1)))) /
        (j + 1).factorial = 0 from
          (congrArg (fun z : ℝ => z / (j + 1).factorial) hs).trans (zero_div _))
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    let i := U.chart k
    have ht : Test (d := j + 1) (U.weight k) (C.chart i) :=
      ⟨U.smooth k, U.compact k, U.inside k⟩
    have hi := weighted ht (f := fun y => liouville (Q i y + A i y)) (fun y hy =>
      (liouville_continuous _).continuousAt.comp
        ((hq i y hy).1.add (ha i y hy).2.1))
    have hj := weighted ht (f := fun y => liouville (Q i y)) (fun y hy =>
      (liouville_continuous _).continuousAt.comp (hq i y hy).1)
    rw [← integral_sub hi hj, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    unfold R liouville
    rw [ContinuousAlternatingMap.sub_apply, ← mul_sub, ← sub_div, mul_div_assoc]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
