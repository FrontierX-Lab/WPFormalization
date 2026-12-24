import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakWeight

/-! Differentiated weights on overlapping real charts. -/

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

def Compatible (C : OpenSmoothChartArrows I J E) (a : I → E → Alt d k) : Prop :=
  ∀ e x, x ∈ C.overlap e → a (C.source e) x =
    (a (C.target e) (C.arrow e x)).compContinuousLinearMap (fderiv ℝ (C.arrow e) x)

variable (C : OpenSmoothChartArrows I J (RealModel (d + 1)))
local notation "V" => RealModel (d + 1)
local notation "m" => 2 * d + 1
local notation "b₀" => Pi.basisFun ℝ (Fin ((2 * d + 1) + 1))

variable (a : I → RealModel (d + 1) → Alt (d + 1) (2 * d + 1))
    (A : I → RealModel (d + 1) → Alt (d + 1) (2 * d + 1 + 1))

def operator (h : ∀ i, ∀ x ∈ C.chart i, Differentials (a i) (A i) x)
    (hc : Compatible C a) : IntegralOperator C where
  val i χ x := realExteriorCutoffDerivative χ (a i) x b₀
  sum i x _ χ η hd he := by
    have hs := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hd j)] at hs
    simp only [realExteriorCutoffDerivative, hs, alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, _root_.sum_apply, ContinuousAlternatingMap.smul_apply]
    simp only [Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  shift e x hx ψ hp := by
    have ht := ((C.smooth e).contDiffAt ((C.overlapOpen e).mem_nhds hx)).differentiableAt
      (by simp)
    have he := realExteriorCutoffDerivative_pullback (a (C.target e)) ht hp
    refine Eq.trans ?_ (realTopForm_comp_basis b₀
      (realExteriorCutoffDerivative ψ (a (C.target e)) (C.arrow e x)) (fderiv ℝ (C.arrow e) x))
    rw [← he]
    simp only [realExteriorCutoffDerivative, hc e x hx]
    rfl
  compact i χ hs hk hi := by
    refine ⟨edge_integrable ⟨hs, hk, hi⟩ (h i) b₀, fun x hx => ?_⟩
    by_contra hn
    apply hx
    change realExteriorCutoffDerivative χ (a i) x b₀ = 0
    rw [edge_zero hn]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
