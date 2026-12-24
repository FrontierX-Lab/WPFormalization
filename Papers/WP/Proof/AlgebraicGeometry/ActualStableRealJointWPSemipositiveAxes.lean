import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiscAxes

/-! Hermitian axis bounds with a possibly degenerate Levi form. -/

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
local notation "E" => RealModel d
local notation "R" => Fin (2 * d)
local notation "Slots" => Fin (2 * WP.dimension g n)

def Semipositive (N : Scalar hr L) (i : Idx) (x : V) : Prop :=
  ∀ u : V, 0 ≤ N.levi i x u (J₀ u)

theorem semipositive_diagonal (hx : x ∈ smoothOpen hr i) (h : Semipositive N i x) (u v : V) :
    2 * ‖N.levi i x u v‖ ≤ N.levi i x u (J₀ u) + N.levi i x v (J₀ v) := by
  have h₁ := h (u + J₀ v)
  have h₂ := h (v + J₀ u)
  rw [levi_sum hx] at h₁ h₂
  have h₃ : N.levi i x v u = -N.levi i x u v := by unfold Scalar.levi; ring
  rw [Real.norm_eq_abs]
  rcases le_total (N.levi i x u v) 0 with hn|hn
  · rw [abs_of_nonpos hn]
    linarith
  rw [abs_of_nonneg hn]
  linarith

theorem semipositive_entry (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (A : V →L[ℝ] V)
    {B : ℝ} (h : ∀ k : Slots, N.levi i x (A (unitVector k)) (J₀ (A (unitVector k))) ≤ B)
    (j k : Slots) : ‖N.levi i x (A (unitVector j)) (A (unitVector k))‖ ≤ B := by
  have hh := semipositive_diagonal hx hp (A (unitVector j)) (A (unitVector k))
  linarith only [hh,h j,h k]

theorem semipositive_matrix (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (A : V →L[ℝ] V)
    {B : ℝ} (h : ∀ k : Slots, N.levi i x (A (unitVector k)) (J₀ (A (unitVector k))) ≤ B)
    (u v : V) :
    ‖N.levi i x (A u) (A v)‖ ≤ ((2 * d₀ : ℕ) * ((2 * d₀ : ℕ) * B)) * (‖u‖ * ‖v‖) := by
  have he (k : Slots) :
      ‖N.levi i x (A u) (A (unitVector k))‖ ≤ (2 * d₀ : ℕ) * B * ‖u‖ := by
    rw [levi_flip,norm_neg]
    exact coordinate_bound (leviMap hx A N (unitVector k)) (semipositive_entry hx hp A h k) u
  have hm := coordinate_bound (leviMap hx A N u) he v
  simp only [mul_assoc] at hm ⊢
  exact hm


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
