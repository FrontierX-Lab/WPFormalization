import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiscPoint

/-! Bounds from finitely many axis probes in the real coordinates. -/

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

def unitVector (k : R) : E := Pi.single k 1

theorem unit_sum (v : E) : (∑ k : R, v k • unitVector k) = v := by
  funext j
  simp [Finset.sum_apply,unitVector,Pi.single_apply]

theorem coordinate_bound {B : ℝ} (F : E →ₗ[ℝ] ℝ) (h : ∀ k, ‖F (unitVector k)‖ ≤ B) (v : E) :
    ‖F v‖ ≤ (2 * d : ℕ) * B * ‖v‖ := by
  calc
    ‖F v‖ = ‖∑ k : R, F (v k • unitVector k)‖ := by rw [← map_sum,unit_sum]
    _ ≤ ∑ k : R, ‖F (v k • unitVector k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : R, B * ‖v‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [map_smul,norm_smul,mul_comm]
      exact mul_le_mul (h k) (norm_le_pi_norm v k) (norm_nonneg _) ((norm_nonneg _).trans (h k))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

def slopeMap (A : V →L[ℝ] V) (N : Scalar hr L) (i : Idx) (x : V) : V →ₗ[ℝ] ℝ where
  toFun v := N.slope i x (A v)
  map_add' u v := by simp [Scalar.slope,mul_add]
  map_smul' a v := by simp [Scalar.slope]; ring

def leviMap (hx : x ∈ smoothOpen hr i) (A : V →L[ℝ] V) (N : Scalar hr L) (u : V) :
    V →ₗ[ℝ] ℝ where
  toFun v := N.levi i x (A u) (A v)
  map_add' v w := by
    simp only [Scalar.levi,second_directional _ _ (N.smooth i x hx)]
    simp only [map_add,_root_.add_apply]
    ring
  map_smul' a v := by
    simp only [Scalar.levi,second_directional _ _ (N.smooth i x hx)]
    simp only [map_smul,_root_.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem levi_flip (N : Scalar hr L) (i : Idx) (x u v : V) :
    N.levi i x u v = -N.levi i x v u := by unfold Scalar.levi; ring

theorem entry_bound (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (A : V →L[ℝ] V)
    {B : ℝ} (h : ∀ k : Slots, N.levi i x (A (unitVector k)) (J₀ (A (unitVector k))) ≤ B)
    (j k : Slots) : ‖N.levi i x (A (unitVector j)) (A (unitVector k))‖ ≤ B := by
  have hh := levi_diagonal hx hp (A (unitVector j)) (A (unitVector k))
  linarith only [hh,h j,h k]

theorem matrix_bound (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (A : V →L[ℝ] V)
    {B : ℝ} (h : ∀ k : Slots, N.levi i x (A (unitVector k)) (J₀ (A (unitVector k))) ≤ B)
    (u v : V) :
    ‖N.levi i x (A u) (A v)‖ ≤ ((2 * d₀ : ℕ) * ((2 * d₀ : ℕ) * B)) * (‖u‖ * ‖v‖) := by
  have he (k : Slots) :
      ‖N.levi i x (A u) (A (unitVector k))‖ ≤ (2 * d₀ : ℕ) * B * ‖u‖ := by
    rw [levi_flip,norm_neg]
    exact coordinate_bound (leviMap hx A N (unitVector k)) (entry_bound hx hp A h k) u
  have hm := coordinate_bound (leviMap hx A N u) he v
  simp only [mul_assoc] at hm ⊢
  exact hm


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
