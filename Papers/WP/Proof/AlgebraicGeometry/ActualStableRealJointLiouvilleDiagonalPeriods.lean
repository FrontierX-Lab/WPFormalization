import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiagonalZeros

/-! Extend isotropy of horizontal period derivatives from real surfaces to complex arguments. -/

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


variable {d : ℕ}
local notation "E" => Model d
local notation "I₀" => Fin d
local notation "Z" => Model d × Model d
local notation "Δ" => diagonalMap d

def horizontalPair (p t : I₀ → Z → ℂ) (u v : E) (z : Z) :=
  ∑ j, (periodD p z u j * periodD t z v j - periodD p z v j * periodD t z u j)

theorem pair_smooth {p t : I₀ → Z → ℂ} {z : Z}
    (hp : ∀ j, ContDiffAt ℂ ∞ (p j) z) (ht : ∀ j, ContDiffAt ℂ ∞ (t j) z) (u v : E) :
    ContDiffAt ℂ ∞ (horizontalPair p t u v) z := by
  have hd (q : I₀ → Z → ℂ) (hq : ∀ j, ContDiffAt ℂ ∞ (q j) z) (w : E) (j : I₀) :
      ContDiffAt ℂ ∞ (fun y => periodD q y w j) z :=
    ((hq j).fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  exact ContDiffAt.sum fun j _ => ((hd p hp u j).mul (hd t ht v j)).sub
    ((hd p hp v j).mul (hd t ht u j))

theorem pair_zero {p t : I₀ → Z → ℂ} {z : Z}
    (h : PeriodFrame p t z) (u v : E) : horizontalPair p t u v z = 0 := by
  obtain ⟨R,k,Q,hR,_,he⟩ := h
  unfold horizontalPair
  rw [he,he,Finset.sum_sub_distrib,coupled_symmetry (period_symmetric hR Q),sub_self]

theorem diagonal_isotropic {p t : I₀ → Z → ℂ} {U W : Set E} {y : RealModel d}
    (hu : Convex ℝ U) (hv : Convex ℝ W) (ho : IsOpen U) (hw : IsOpen W)
    (hy : Δ y ∈ U ×ˢ W) (hp : ∀ z ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) z)
    (ht : ∀ z ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (t j) z)
    (he : ∀ᶠ x in 𝓝 y, PeriodFrame p t (Δ x)) :
    Isotropic p t U W := by
  intro z hz u v
  have hs : DifferentiableOn ℂ (horizontalPair p t u v) (U ×ˢ W) :=
    fun x hx => ((pair_smooth (hp x hx) (ht x hx) u v).differentiableAt
      (by simp)).differentiableWithinAt
  exact diagonal_zero (ho.prod hw) (hu.prod hv) hs hy
    (he.mono fun _ h => pair_zero h u v) z hz


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
