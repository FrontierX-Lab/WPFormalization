import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanDeterminant

/-! Diagonal estimates control all mixed entries of the positive Levi form. -/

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

theorem levi_nonneg (h : N.Positive i x) (v : V) : 0 ≤ N.levi i x v (J₀ v) := by
  by_cases hv : v = 0
  · simp [hv,Scalar.levi]
  exact (h v hv).le

theorem levi_sum (hx : x ∈ smoothOpen hr i) (u v : V) :
    N.levi i x (u + J₀ v) (J₀ (u + J₀ v)) =
      N.levi i x u (J₀ u) + N.levi i x v (J₀ v) - 2 * N.levi i x u v := by
  have ht := N.levi_rotate i hx v u
  have hs := N.smooth i x hx
  simp only [Scalar.levi,second_directional _ _ hs] at ht ⊢
  simp only [map_add,rotation_two,map_neg,
    _root_.add_apply,_root_.neg_apply] at ht ⊢
  linear_combination ht

theorem levi_diagonal (hx : x ∈ smoothOpen hr i) (h : N.Positive i x) (u v : V) :
    2 * ‖N.levi i x u v‖ ≤ N.levi i x u (J₀ u) + N.levi i x v (J₀ v) := by
  have h₁ := levi_nonneg h (u + J₀ v)
  have h₂ := levi_nonneg h (v + J₀ u)
  rw [levi_sum hx] at h₁ h₂
  have h₃ : N.levi i x v u = -N.levi i x u v := by unfold Scalar.levi; ring
  rw [Real.norm_eq_abs]
  rcases le_total (N.levi i x u v) 0 with hn|hn
  · rw [abs_of_nonpos hn]
    linarith
  rw [abs_of_nonneg hn]
  linarith

theorem levi_scale (hx : x ∈ smoothOpen hr i) (u v : V) (a b : ℝ) :
    N.levi i x (a • u) (b • v) = (a * b) * N.levi i x u v := by
  simp only [Scalar.levi,second_directional _ _ (N.smooth i x hx)]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

theorem levi_bound (hx : x ∈ smoothOpen hr i) (h : N.Positive i x)
    {A : V →L[ℝ] V} {B : ℝ}
    (hd : ∀ v, N.levi i x (A v) (J₀ (A v)) ≤ B * ‖v‖ ^ 2) (u v : V) :
    ‖N.levi i x (A u) (A v)‖ ≤ B * (‖u‖ * ‖v‖) := by
  by_cases hu : u = 0
  · simp [hu,Scalar.levi]
  by_cases hv : v = 0
  · simp [hv,Scalar.levi]
  have hp : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have ht := (levi_diagonal hx h (A (‖v‖ • u)) (A (‖u‖ • v))).trans
    (add_le_add (hd _) (hd _))
  rw [map_smul,map_smul,levi_scale hx,norm_mul,norm_smul,norm_smul,
    Real.norm_of_nonneg (norm_nonneg u),Real.norm_of_nonneg (norm_nonneg v),mul_comm ‖v‖ ‖u‖,
    Real.norm_of_nonneg hp.le] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht]

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
