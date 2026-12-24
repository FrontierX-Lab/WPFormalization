import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDescent

/-! Integration of the normalized curvature square gives the trace form on the actual fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)


def traceDensity (φ : ι → E × ℂ → ℝ) (u v : E) (i : ι) (z : ℂ) :=
  C.weight i i (x, z) *
    traceWedge (deformation J (φ i) u (x, z)) (deformation J (φ i) v (x, z))

def integrated (φ : ι → E × ℂ → ℝ) (u v : E) :=
  ∑ i, ∫ z, traceDensity C φ u v i z

namespace Hyperbolic

variable {C} {A : Curvature C} {φ : ι → E × ℂ → ℝ}

theorem exact_density (h : Hyperbolic A φ) (u v : E) (i : ι) :
    traceDensity C φ u v i = fun z =>
      2 * π ^ 2 * C.square A u v i z - 4 * π * ((fibre C).weight i i z *
        hessian Radial.J ((h.descent u v).val i) 1 Complex.I z) := by
  funext z
  rw [traceDensity,Relative.Cover.square,← read_wedge]
  change _ = 2 * π ^ 2 * (C.weight i i (x, z) * second A u v i z) -
    4 * π * (C.weight i i (x, z) *
      hessian Radial.J (Relative.restrict x (residual J (φ i) u v)) 1 Complex.I z)
  by_cases hi : (x, z) ∈ tsupport (C.weight i i)
  · rw [h.square_eq (Or.inl hi)]
    have he := differential_identity J (h.1 i) u v x z (h.2 i z (Or.inl hi)).1
    dsimp only at he
    linear_combination -C.weight i i (x, z) * he
  · simp [(notMem_tsupport_iff_eventuallyEq.mp hi).self_of_nhds]

theorem trace_integrable (h : Hyperbolic A φ) (u v : E) (i : ι)
    (hi : Integrable (C.square A u v i)) : Integrable (traceDensity C φ u v i) := by
  rw [h.exact_density]
  exact (hi.const_mul _).sub ((integrable_field _ (h.descent u v) i).const_mul _)

theorem integrate (h : Hyperbolic A φ) (u v : E)
    (hi : ∀ i, Integrable (C.square A u v i)) :
    integrated C φ u v = 2 * π ^ 2 * ∑ i, ∫ z, C.square A u v i z := by
  let K := fibre C
  let D := h.descent u v
  have he (i : ι) : (∫ z, traceDensity C φ u v i z) =
      2 * π ^ 2 * (∫ z, C.square A u v i z) -
      4 * π * (∫ z, K.weight i i z * hessian Radial.J (D.val i) 1 Complex.I z) := by
    rw [h.exact_density, integral_sub ((hi i).const_mul _) ((integrable_field K D i).const_mul _),
      integral_const_mul, integral_const_mul]
  unfold integrated
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hs := stokes K D
  unfold Plane.Cover.integral at hs
  rw [hs,mul_zero,sub_zero]

theorem height (h : Hyperbolic A φ) (u v : E)
    {f g : Relative.Field C} (hJ : ∀ r, J (J r) = -r) (hs : C.Separate f A g) :
    2 * π ^ 2 * hessian J (C.height f A g hJ) u v x = integrated C φ u v := by
  rw [C.push_square f A u v g hJ hs, h.integrate u v (C.integrable_square f A u v g hJ hs)]

end Hyperbolic

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
