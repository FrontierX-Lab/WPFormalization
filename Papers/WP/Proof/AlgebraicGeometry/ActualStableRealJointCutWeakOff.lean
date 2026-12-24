import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakMass

/-! A singular background needs no extension if the correction vanishes near its singular set. -/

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

theorem transgress_zero (Q A : Alt d 2) (j : ℕ) : transgress Q A 0 j = 0 := by
  induction j with
  | zero => simp [transgress]
  | succ j ih => simp [transgress, ih]

theorem mass_off (C : OpenSmoothChartArrows I J E) (U : TracePartition C N) (hu : U.Exchange U)
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (h : ∀ i, ∀ x ∈ C.chart i,
      (Differentials (Q i) 0 x ∧ Differentials (η i) (A i) x) ∨
      ∀ᶠ y in 𝓝 x, η i y = 0 ∧ A i y = 0)
    (hc : ∀ e x, x ∈ C.overlap e → η (C.source e) x = 0 ∧ η (C.target e) (C.arrow e x) = 0 ∨
      Q (C.source e) x = (Q (C.target e) (C.arrow e x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow e) x) ∧
      η (C.source e) x = (η (C.target e) (C.arrow e x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow e) x) ∧
      A (C.source e) x = (A (C.target e) (C.arrow e x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow e) x))
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x))) :
    (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
       ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x) := by
  cases d with
  | zero => simp only [liouville, power]
  | succ j =>
    let P := fun i x => transgress (Q i x) (A i x) (η i x) j
    let R := fun i x => power (Q i x + A i x) (j + 1) - power (Q i x) (j + 1)
    have ht (i) (x) (hx : x ∈ C.chart i) : Differentials (P i) (R i) x := by
      rcases h i x hx with ⟨hq, ha⟩ | hz
      · exact hq.transgression ha j
      apply Differentials.zero.congr
      · filter_upwards [hz] with y hy
        unfold P
        rw [hy.1, hy.2, transgress_zero, Pi.zero_apply]
      filter_upwards [hz] with y hy
      unfold R
      rw [hy.2, add_zero, sub_self, Pi.zero_apply]
    have hp : Compatible C P := by
      intro e x hx
      unfold P
      rcases hc e x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
      · rw [h₁, h₂, transgress_zero, transgress_zero]
        rfl
      rw [h₁, h₂, h₃, transgress_pullback]
    have hs := stokes C P R ht hp U hu
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (show (∑ k, ∫ y,
      U.weight k y * R (U.chart k) y (Pi.basisFun ℝ (Fin (2 * j + 1 + 1)))) /
        (j + 1).factorial = 0 from
          (congrArg (fun z : ℝ => z / (j + 1).factorial) hs).trans (zero_div _))
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    let i := U.chart k
    have hT : Test (d := j + 1) (U.weight k) (C.chart i) :=
      ⟨U.smooth k, U.compact k, U.inside k⟩
    have hj : Integrable (fun y => U.weight k y * liouville (Q i y + A i y)) := by
      have hr := weighted_alt hT (fun _ hy => (ht _ _ hy).2.1)
        (Pi.basisFun ℝ (Fin (2 * j + 1 + 1)))
      refine (((hr.div_const ((j + 1).factorial : ℝ))).add (hi k)).congr ?_
      filter_upwards with y
      change U.weight k y * R i y (Pi.basisFun ℝ (Fin (2 * (j + 1)))) / (j + 1).factorial +
        U.weight k y * liouville (Q i y) = _
      unfold R liouville
      rw [ContinuousAlternatingMap.sub_apply, mul_sub, sub_div, mul_div_assoc, mul_div_assoc,
        sub_add_cancel]
    rw [← integral_sub hj (hi k), ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    unfold R liouville
    rw [ContinuousAlternatingMap.sub_apply, ← mul_sub, ← sub_div, mul_div_assoc]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
