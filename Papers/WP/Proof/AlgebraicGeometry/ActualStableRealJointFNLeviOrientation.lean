import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviInvariance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPositiveForms

/-! A positive Levi form gives a nonnegative top density in real interleaved coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr


namespace PositiveLevi

open Matrix
open scoped MatrixOrder ComplexOrder
variable {d : ℕ}

local notation "ρ" => ContinuousLinearEquiv.symm (complexify d)
local notation "J" => rotation d

theorem real_smul (c : ℂ) (v : Model d) :
    ρ (c • v) = c.re • ρ v + c.im • J (ρ v) := by
  apply (complexify d).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul _ c.re,map_smul _ c.im,
    complex_rotation,ContinuousLinearEquiv.apply_symm_apply,← Complex.coe_smul,← Complex.coe_smul,
    smul_smul,← add_smul,Complex.re_add_im]

variable (α : Alt d 2)
local notation "β" => bilinear α

def pair (u v : Model d) : ℂ :=
  ⟨β (ρ u) (J (ρ v)), β (ρ u) (ρ v)⟩

theorem pair_right (c : ℂ) (u v : Model d) : pair α u (c • v) = c * pair α u v := by
  apply Complex.ext <;>
    simp only [pair,real_smul,map_add,map_smul,rotation_two,map_neg,smul_eq_mul,
      Complex.mul_re,Complex.mul_im]
  ring

theorem pair_add (u v w : Model d) : pair α u (v + w) = pair α u v + pair α u w := by
  apply Complex.ext <;> simp [pair]

theorem pair_star (h : ∀ u v, α ![J u, J v] = α ![u, v])
    (u v : Model d) : star (pair α u v) = pair α v u := by
  have hr' : β (ρ u) (J (ρ v)) = β (ρ v) (J (ρ u)) := by
    have he : β (J (ρ v)) (J (J (ρ u))) = β (ρ v) (J (ρ u)) := h _ _
    rw [rotation_two,map_neg] at he
    exact (swap_pair α _ _).trans he
  have hi : -(β (ρ u) (ρ v)) = β (ρ v) (ρ u) := (swap_pair α _ _).symm
  apply Complex.ext
  · exact hr'
  · exact hi

def form (h : ∀ u v, α ![J u, J v] = α ![u, v]) : Model d →ₗ⋆[ℂ] Model d →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (pair α)
    (fun u v z => by
      rw [← pair_star α h z (u + v),pair_add,star_add,pair_star α h,pair_star α h])
    (fun c u v => by
      rw [← pair_star α h v (c • u),pair_right,star_mul',pair_star α h]
      rfl)
    (pair_add α) (pair_right α)

theorem nonneg (h : ∀ u v, α ![J u, J v] = α ![u, v])
    (hp : ∀ u, 0 ≤ α ![u, J u]) : 0 ≤ liouville α := by
  apply realize α (form α h)
  · rw [LinearMap.isPosSemidef_def,LinearMap.isNonneg_def]
    refine ⟨⟨pair_star α h⟩,fun x => Complex.nonneg_iff.mpr ⟨hp _,?_⟩⟩
    change 0 = α ![ρ x, ρ x]
    linarith [swap_pair α (ρ x) (ρ x)]
  intro u v
  change β (ρ (complexify d u)) (ρ (complexify d v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

end PositiveLevi
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
