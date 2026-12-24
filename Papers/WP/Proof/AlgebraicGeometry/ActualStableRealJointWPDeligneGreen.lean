import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneCuff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleFibre

/-! Green symmetry in the actual partition of the fibre, with supported test densities. -/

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

def weighted (K : Plane.Cover ι) : (D) →ₗ[ℝ] ℝ where
  toFun d := K.integral fun i => d i
  map_add' f g := by
    unfold Plane.Cover.integral
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi (d : D) : Integrable (fun z => K.weight i i z * d i z) :=
      ((K.smooth i i).continuous.mul (d i).continuous).integrable_of_hasCompactSupport
        (K.compact i).mul_right
    simp only [Pi.add_apply, ContinuousMap.add_apply, mul_add]
    exact integral_add (hi f) (hi g)
  map_smul' r f := by
    unfold Plane.Cover.integral
    simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, ContinuousMap.smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

variable {K : Plane.Cover ι} (f g : Plane.Field K)

theorem eq_weighted {a b : D}
    (h : ∀ i z, K.weight i i z ≠ 0 → a i z = b i z) :
    weighted K a = weighted K b := by
  change K.integral _ = K.integral _
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : K.weight i i z = 0
  · rw [hz, zero_mul, zero_mul]
  exact congrArg (_ * ·) (h i z hz)

def field : D := fun i => ⟨f.val i, (f.smooth i).continuous⟩

def laplace : D := fun i => ⟨hessian Radial.J (f.val i) 1 Complex.I, by
  have hs : ContDiff ℝ ∞ (hessian Radial.J (f.val i) 1 Complex.I) :=
    contDiff_const.mul ((smooth_dir (smooth_dir (f.smooth i) _) _).sub
      (smooth_dir (smooth_dir (f.smooth i) _) _))
  exact hs.continuous⟩

def bracket : D := field f * laplace g - field g * laplace f

theorem cancel : weighted K (bracket f g) = 0 := by
  rw [bracket, map_sub, sub_eq_zero]
  exact (K.green f g).trans ((congrArg ((4 * π)⁻¹ * ·) (K.pairing_swap f g)).trans
    (K.green g f).symm)

end Variation

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
