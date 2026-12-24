import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundary
import Papers.WP.Proof.Geometry.DirichletBoundary

/-! The original lower graph has zero area, including every change of
active comparison circle. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

/-- The global lower boundary of the actual framed origin height cell is
area null. Every point of the graph in the half-plane lies on the circle
of a nonstabilizing original deck comparison. -/
theorem actual_originRedHeight_graph_volume_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    volume {z : ℍ | z.im = originRedHeight Γ P z.re} = 0 := by
  let D := {a : Γ // (inFrame P (a : SL(2, ℝ))) 1 0 ≠ 0}
  let M (a : D) := inFrame P (a.val : SL(2, ℝ))
  let boundary (a : D) := {z : ℍ |
    (M a 1 0)^2 * (z.re^2 + z.im^2) + (2*M a 1 0*M a 1 1)*z.re +
      ((M a 1 1)^2-1) = 0}
  apply measure_mono_null (t := ⋃ a : D, boundary a)
  · intro z hz
    obtain ⟨F,hF⟩ := actual_origin_redHeight_attained_on_finite_circles Γ P p hp hForm
      z.re z.re (z.im/2) (half_pos z.im_pos)
    obtain ⟨a,_,hc,_,hEq⟩ := hF z.re ⟨le_rfl,le_rfl⟩ (by
      have h := z.im_pos
      change z.im = originRedHeight Γ P z.re at hz
      linarith)
    refine mem_iUnion.mpr ⟨⟨a,hc⟩,?_⟩
    change z.im = originRedHeight Γ P z.re at hz
    rw [← hz] at hEq
    simp only [boundary,M,mem_ofPred_eq]
    linear_combination hEq
  · apply measure_iUnion_null
    intro a
    exact volume_quadratic_zero _ _ _ (.inl (pow_ne_zero 2 a.property))

end WP.V5.Brownian.BC
