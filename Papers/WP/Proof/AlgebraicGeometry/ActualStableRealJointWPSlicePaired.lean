import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeEnergy

/-! Pair the two projected terms disk by disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}
open Relative
variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E}
    (C : Cover ι J a) (F : Field C) (A A' : Curvature C)

omit [FiniteDimensional ℝ E] in
theorem paired_push (b c : E) :
    ∑ k, hessian J (push (C.term F A k + C.term F A' k)) b c a =
    ∑ k, ∫ z, C.weight k k (a, z) * (wedge J (F.val k) (A.form k) b c (a, z) +
      wedge J (F.val k) (A'.form k) b c (a, z)) := by
  have ht (k : ι) := (C.term_test F A k).add (C.term_test F A' k)
  rw [← hessian_push_sum J ht, ← C.combined F A b c F A']
  have he (k : ι) :
      push (C.term F A k + C.term F A' k) = push (C.term F A k) + push (C.term F A' k) := by
    funext y
    exact integral_add (integrable y (C.term_test F A k).smooth.continuous
      (C.term_test F A k).compact) (integrable y (C.term_test F A' k).smooth.continuous
      (C.term_test F A' k).compact)
  simp only [he, Finset.sum_add_distrib, Cover.value]

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
