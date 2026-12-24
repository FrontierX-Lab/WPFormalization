import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakOperator

/-! Stokes for compatible locally approximated forms on the chart diagram. -/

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

variable (C : OpenSmoothChartArrows I J (RealModel (d + 1)))
local notation "V" => RealModel (d + 1)
local notation "m" => 2 * d + 1
local notation "b₀" => Pi.basisFun ℝ (Fin ((2 * d + 1) + 1))

variable (a : I → RealModel (d + 1) → Alt (d + 1) (2 * d + 1))
    (A : I → RealModel (d + 1) → Alt (d + 1) (2 * d + 1 + 1))
    (h : ∀ i, ∀ x ∈ C.chart i, Differentials (a i) (A i) x)
    (hc : Compatible C a)


include h hc in
theorem stokes (U : TracePartition C N) (hu : U.Exchange U) :
    (∑ k, ∫ y, U.weight k y * A (U.chart k) y b₀) = 0 := by
  let L := operator C a A h hc
  have h₁ (i : I) (y : V) : L.val i (fun _ => 1) y = 0 := by
    simp [L, operator, realExteriorCutoffDerivative, ← alternatizeUncurryFinCLM_apply]
  have h₂ (k : Fin N) :
      (∫ y, L.val (U.chart k) (U.weight k) y) +
        (∫ y, U.weight k y * A (U.chart k) y b₀) = 0 := by
    have hk : Test (d := d + 1) (U.weight k) (C.chart (U.chart k)) :=
      ⟨U.smooth k, U.compact k, U.inside k⟩
    have hi := (L.compact _ _ (U.smooth k) (U.compact k) (U.inside k)).1
    have hj := weighted_alt hk (fun _ hy => (h _ _ hy).2.1) b₀
    rw [← integral_add hi hj]
    refine Eq.trans ?_ (chart_zero (C.chartOpen _) (h _) hk b₀)
    apply integral_congr_ae
    filter_upwards with y
    rw [tested, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    rfl
  have hz := Finset.sum_eq_zero (s := Finset.univ) fun k _ => h₂ k
  rw [Finset.sum_add_distrib, U.exchange_sum U hu L] at hz
  simpa only [h₁, mul_zero, integral_zero, Finset.sum_const_zero, zero_add] using hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
