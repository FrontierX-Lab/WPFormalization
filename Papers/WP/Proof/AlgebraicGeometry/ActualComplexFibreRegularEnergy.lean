import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreOmitFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSmoothPush
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSlice

/-! On the smooth part of a nodal family one can work in finitely many
submersion boxes. They need not cover the fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι]

structure Regular (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  wt : ι → E × ℂ → ℝ
  first : ι → E × ℂ → ℝ
  second : ι → E × ℂ → ℝ
  curvature : ι → E × ℂ → ℝ
  cutoff : ∀ i, Test (wt i)
  fst : ∀ i, ContDiff ℝ ∞ (first i)
  snd : ∀ i, ContDiff ℝ ∞ (second i)
  curv : ∀ i, ContDiff ℝ ∞ (curvature i)

namespace Regular

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

variable (R : Regular ι E)

def residual (i : ι) :=
  R.curvature i - hessian (product (ContinuousLinearMap.id ℝ E)) (R.first i) a b

omit [Fintype ι] in
theorem aux (i : ι) : ContDiff ℝ ∞ (R.residual i) := by
  apply (R.curv i).sub
  exact contDiff_const.mul
    ((smooth_dir (smooth_dir (R.fst i) _) _).sub (smooth_dir (smooth_dir (R.fst i) _) _))

def term (i : ι) := R.wt i * (R.first i * R.curvature i)
def other (i : ι) := R.wt i * (R.second i * R.residual i)

def height (y : E) := (∑ i, push (R.term i) y) + ∑ i, push (R.other i) y

theorem smooth [FiniteDimensional ℝ E] : ContDiff ℝ ∞ R.height :=
  (ContDiff.sum fun i _ =>
    push_smooth ((R.cutoff i).mul_right ((R.fst i).mul (R.curv i)))).add
    (ContDiff.sum fun i _ =>
      push_smooth ((R.cutoff i).mul_right ((R.snd i).mul (R.aux i))))

variable {κ V : Type} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    {K : Plane.Cover κ} (T : Plane.Tests K V) (s t : V)
    {Ω : κ → ℂ → ℝ} (hΩ : ∀ j, Continuous (Ω j)) (y : E)

theorem fibre (e : ι ↪ κ) (hn : ∀ i z, 0 ≤ K.weight i i z)
    (hz : ∀ j ∉ Set.range e, ∀ z, z ∈ tsupport (K.weight j j) →
      Ω j z = 0 ∧ hessian Radial.J (T.value t j) 1 Complex.I z = 0)
    (hw : ∀ i, K.weight (e i) (e i) = restrict y (R.wt i))
    (hf : ∀ i, T.value t (e i) = restrict y (R.first i))
    (hg : ∀ i, T.value s (e i) = restrict y (R.second i))
    (ha : ∀ i, Ω (e i) = restrict y (R.curvature i)) :
    R.height y = (T.energy hΩ).height s t := by
  rw [flat_height T s t hΩ hn e hz]
  simp only [height, term, other, push, Pi.mul_apply, residual, Plane.Tests.residual, hf, hg,
    ha, hw, restrict_hessian y (ContinuousLinearMap.id ℝ E) (R.fst _), Pi.sub_apply,
    restrict]

end Regular

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
