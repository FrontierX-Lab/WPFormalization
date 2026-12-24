import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneGreen

/-! Changing both truncated sections shifts their height by the sum of the two curvature
  integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Physical.Liouville
open Relative
variable {ι : Type} [Fintype ι]
local notation "D" => ι → ContinuousMap ℂ ℝ

namespace Variation

variable {K : Plane.Cover ι} (f g t v u : Plane.Field K) (A B : ι → ContinuousMap ℂ ℝ)

def localHeight : D := field f * A + field g * (A - laplace f)

theorem height_change
    (hA : ∀ i z, K.weight i i z ≠ 0 → B i z - A i z = laplace u i z)
    (hf : ∀ i z, K.weight i i z ≠ 0 →
      t.val i z = f.val i z + u.val i z ∨ B i z = laplace v i z)
    (hg : ∀ i z, K.weight i i z ≠ 0 →
      v.val i z = g.val i z + u.val i z ∨ A i z = laplace f i z) :
    weighted K (localHeight t v B) = weighted K (localHeight f g A) +
      weighted K (field u * (A + B)) := by
  have he : weighted K (localHeight t v B) =
      weighted K (localHeight f g A + field u * (A + B) + bracket f u + bracket v u +
        bracket t v + bracket v f) := by
    apply eq_weighted
    intro i z hz
    have he₁ : (field t i z - field f i z - field u i z) * (B i z - laplace v i z) = 0 := by
      rcases hf i z hz with h | h
      · exact mul_eq_zero_of_left (by change t.val i z - f.val i z - u.val i z = 0; rw [h]; ring) _
      exact mul_eq_zero_of_right _ (sub_eq_zero.mpr h)
    have he₂ : (field v i z - field g i z - field u i z) * (A i z - laplace f i z) = 0 := by
      rcases hg i z hz with h | h
      · exact mul_eq_zero_of_left (by change v.val i z - g.val i z - u.val i z = 0; rw [h]; ring) _
      exact mul_eq_zero_of_right _ (sub_eq_zero.mpr h)
    simp only [localHeight, bracket, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply]
    linear_combination he₁ + he₂ + (field f i z + field v i z) * (hA i z hz)
  rw [he, map_add, map_add, map_add, map_add, map_add,
    cancel, cancel, cancel, cancel, add_zero, add_zero, add_zero, add_zero]

end Variation

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
