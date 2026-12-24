import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePositive

/-! Hyperbolicity alone controls the integrals of the canonical square and the trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
local notation "Z₀" => (ver E 1, ver E Complex.I)

open MeasureTheory
open scoped Real

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}
    {K : Relative.Cover ι J x} {A : Curvature K} {φ : ι → E × ℂ → ℝ}

namespace Hyperbolic

theorem square_density (h : Hyperbolic A φ) (u v : E) (i : ι) :
    K.square A u v i = fun z => (fibre K).weight i i z *
      ((Real.exp (φ i (x, z)) / π * residual J (φ i) u v (x, z)) / -(π / 2)) := by
  funext z
  rw [Relative.Cover.square, ← read_wedge]
  change K.weight i i (x, z) * second A u v i z = K.weight i i (x, z) * _
  by_cases hw : K.weight i i (x, z) = 0
  · simp only [hw, zero_mul]
  have hi : locus K i z := Or.inl (subset_tsupport _ hw)
  rw [← h.vertical_eq hi, h.ratio hi,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr (by positivity))]

theorem square_finite (h : Hyperbolic A φ) (u v : E) (i : ι) :
    Integrable (K.square A u v i) := by
  rw [h.square_density]
  let t := fun z : ℂ =>
    (Real.exp (φ i (x, z)) / π * residual J (φ i) u v (x, z)) / -(π / 2)
  have ht : Continuous t := by
    have hf := (h.1 i).continuous
    have hg := (residual_smooth J (h.1 i) u v).continuous
    unfold t
    fun_prop
  exact Continuous.integrable_of_hasCompactSupport
    (((fibre K).smooth i i).continuous.mul ht) (((fibre K).compact i).mul_right (f' := t))

theorem trace_finite (h : Hyperbolic A φ) (u v : E) (i : ι) :
    Integrable (traceDensity K φ u v i) :=
  h.trace_integrable u v i (h.square_finite u v i)

end Hyperbolic

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
