import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleGenerating

/-! The Levi form is the pullback of the canonical two-form in the real action coordinates. -/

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
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {l : Fin (WP.dimension g n) → RealModel (WP.dimension g n) → ℝ}


variable {f : RealModel (WP.dimension g n) → ℝ}
    {t : Fin (WP.dimension g n) → RealModel (WP.dimension g n) → ℝ}

theorem dir_diff (h : ContDiffAt ℝ ∞ f x) (v : V) : DifferentiableAt ℝ (dir v f) x :=
  ((h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply
    contDiffAt_const).differentiableAt (by simp)

theorem dir_commutes (h : ContDiffAt ℝ ∞ f x) (u v : V) :
    dir u (dir v f) x = dir v (dir u f) x := by
  unfold dir
  rw [second_directional _ _ h,second_directional _ _ h,h.isSymmSndFDerivAt (by simp) u v]

theorem action_derivative (hl : ∀ j, DifferentiableAt ℝ (l j) x)
    (ht : ∀ j, ContDiffAt ℝ ∞ (t j) x) (hf : ContDiffAt ℝ ∞ f x) (u v : V) :
    dir u (actionForm l t f v) x =
      (∑ j, (l j x * dir u (dir v (t j)) x + dir v (t j) x * dir u (l j) x)) -
        dir u (dir v f) x := by
  have hq := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hl j).hasFDerivAt.fun_mul (dir_diff (ht j) v).hasFDerivAt)
  have hd := hq.sub (dir_diff hf v).hasFDerivAt
  have he := congrArg (fun D : V →L[ℝ] ℝ => D u) hd.fderiv
  simp only [_root_.sub_apply,_root_.sum_apply,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul] at he
  exact he

theorem action_difference (hl : ∀ j, DifferentiableAt ℝ (l j) x)
    (ht : ∀ j, ContDiffAt ℝ ∞ (t j) x) (hf : ContDiffAt ℝ ∞ f x) (u v : V) :
    dir u (actionForm l t f v) x - dir v (actionForm l t f u) x =
      ∑ j, (dir u (l j) x * dir v (t j) x - dir v (l j) x * dir u (t j) x) := by
  rw [action_derivative hl ht hf,action_derivative hl ht hf,dir_commutes hf u v,
    sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [dir_commutes (ht j) u v]
  ring

theorem slope_difference (hx : x ∈ smoothOpen hr i) (u v : V) :
    N.levi i x u v = dir u (fun z => N.slope i z v) x - dir v (fun z => N.slope i z u) x := by
  have he (w q : V) : dir q (fun z => N.slope i z w) x =
      (4 * π)⁻¹ * dir q (dir (J₀ w) (N.value i)) x := by
    have hd := ((dir_diff (N.smooth i x hx) (J₀ w)).hasFDerivAt.const_mul (4 * π)⁻¹)
    exact congrArg (fun D : V →L[ℝ] ℝ => D q) hd.fderiv
  rw [he,he,← mul_sub]
  rfl

theorem levi_generated (hx : x ∈ smoothOpen hr i) (h : Generated (N.value i) l T A x)
    (hl : ∀ j, DifferentiableAt ℝ (l j) x) (u v : V) :
    N.levi i x u v = ∑ j, (dir u (l j) x * dir v (realPart (T j)) x -
      dir v (l j) x * dir u (realPart (T j)) x) := by
  rw [slope_difference hx]
  unfold dir
  rw [(generated_germ h v).fderiv_eq,(generated_germ h u).fderiv_eq]
  exact action_difference hl (fun j => (parts_smooth (h.self_of_nhds.2.1 j).1).1)
    (parts_smooth h.self_of_nhds.1).1 u v


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
