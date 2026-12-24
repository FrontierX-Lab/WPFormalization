import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSlice

/-! The relative energy is the symmetric fibre energy on every slice
using the same weights. In particular the Green localization applies
directly to the potential whose Hessian gives the projected square. -/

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

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} {C : Cover ι J x}
    (f : Field C) (A : Curvature C) (g : Field C) (hJ : ∀ u, J (J u) = -u)
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {K : Plane.Cover ι} (T : Plane.Tests K V) (s t : V) (y : E)
local notation "a" => ver E 1
local notation "b" => ver E Complex.I

namespace Curvature

def vertical (i : ι) := restrict y (coefficients (A.form i) a b)

theorem continuous (i : ι) : Continuous (A.vertical y i) :=
  ((A.closed i).smooth a b).continuous.comp (continuous_const.prodMk continuous_id)

end Curvature

theorem height_eq
    (hw : ∀ i, K.weight i i = restrict y (C.weight i i))
    (hn : ∀ i z, 0 ≤ K.weight i i z)
    (hf : ∀ i, T.value t i = restrict y (f.val i))
    (hg : ∀ i, T.value s i = restrict y (g.val i)) :
    C.height f A g hJ y = (T.energy (A.continuous y)).height s t := by
  rw [Cover.height, Pi.add_apply, Energy.height, T.test _ hn]
  apply congrArg₂ (· + ·)
  · change C.value f A y = K.integral fun i z => T.value t i z * A.vertical y i z
    simp only [Cover.value, Finset.sum_apply, push, Cover.term, Plane.Cover.integral, hw, hf,
      Curvature.vertical, restrict, Pi.mul_apply, mul_assoc]
  · simp only [Cover.value, Finset.sum_apply, push, Cover.term, Plane.Cover.integral, hw, hg,
      Plane.Tests.residual, Curvature.correction_eq, Pi.sub_apply, Pi.mul_apply, hf,
      restrict_hessian y J (f.smooth _), Curvature.vertical, restrict, mul_assoc]

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
