import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonHeight

/-! Each complex nodal coordinate contributes two real directions to the Jacobian. -/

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

namespace Poincare
variable {d : ℕ}

theorem diagonal_energy (b : Fin d → Bool) {z : Model d} (hz : z ∈ poly b) :
    ∃ a : ℝ, |(diagonal b z).det| = a ^ 2 ∧ ∀ u : Model d, ∃ v : Model d,
      diagonal b z v = a • u ∧ ‖v‖ ≤ 3 ^ d * ‖u‖ := by
  let w := fun i => if b i then width (z i) else 1
  have hw : ∀ i, 0 < w i ∧ w i ≤ 3 := by
    intro i
    unfold w
    split
    · rename_i h
      exact ⟨width_pos ((hz i).1 h), width_le ((hz i).1 h)⟩
    norm_num
  let t := fun i => ∏ j ∈ Finset.univ.erase i, w j
  refine ⟨∏ i, w i, ?_, ?_⟩
  · have hh (i : Fin d) : (block (b i) (z i)).det = w i ^ 2 := by
      change LinearMap.det (w i • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = _
      rw [LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id, mul_one]
    rw [diagonal, ContinuousLinearMap.det_pi]
    simp_rw [hh]
    rw [Finset.prod_pow, abs_of_nonneg (sq_nonneg _)]
  intro u
  refine ⟨fun i => t i • u i, ?_, ?_⟩
  · funext i
    change w i • t i • u i = (∏ j, w j) • u i
    rw [smul_smul, show w i * t i = ∏ j, w j from
      Finset.mul_prod_erase _ w (Finset.mem_univ i)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have ht : 0 < t i := Finset.prod_pos fun j _ => (hw j).1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  apply mul_le_mul _ (norm_le_pi_norm u i) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∏ _j ∈ Finset.univ.erase i, (3 : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ => (hw j).1.le) (fun j _ => (hw j).2)
    _ ≤ (3 : ℝ) ^ d := by
      rw [Finset.prod_const]
      apply pow_le_pow_right₀ (by norm_num)
      simpa only [Fintype.card_fin] using (Finset.univ.erase i).card_le_univ

end Poincare

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
