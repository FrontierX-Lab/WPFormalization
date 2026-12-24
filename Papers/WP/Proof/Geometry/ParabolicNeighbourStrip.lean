import Papers.WP.Proof.Geometry.ParabolicFiniteWindow
import Papers.WP.Proof.Geometry.DirichletCuspStrip

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

theorem dist_le_iff_in_frame (P : SL(2, ℝ)) (z o s : ℍ) :
    dist z o ≤ dist z s ↔ dist (P⁻¹ • z) (P⁻¹ • o) ≤ dist (P⁻¹ • z) (P⁻¹ • s) := by
  rw [(isometry_smul ℍ P⁻¹).dist_eq, (isometry_smul ℍ P⁻¹).dist_eq]

/-- Only the two original neighbour comparisons are needed; no membership in
the full cell and no strip condition is assumed. -/
theorem frame_strip_of_neighbours (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o z : ℍ) (hplus : dist z o ≤ dist z (γ • o))
    (hminus : dist z o ≤ dist z (γ⁻¹ • o)) :
    |(P⁻¹ • z).re - (P⁻¹ • o).re| ≤ |q| / 2 := by
  have heplus := framed_orbit_zpow Γ P γ q hform o 1 1
  simp only [zpow_one, mul_one, one_smul, Int.cast_one, one_mul] at heplus
  have heminus := framed_orbit_zpow Γ P γ q hform o 1 (-1)
  simp only [zpow_neg_one, mul_one, one_smul, Int.cast_neg, Int.cast_one,
    neg_one_mul] at heminus
  have hp := (dist_le_iff_in_frame P z o (γ • o)).mp hplus
  have hn := (dist_le_iff_in_frame P z o (γ⁻¹ • o)).mp hminus
  rw [heplus, dist_le_horizontal_shift_iff] at hp
  rw [heminus, dist_le_horizontal_shift_iff] at hn
  by_cases hpos : 0 < q
  · rw [abs_of_pos hpos, abs_le]
    constructor <;> nlinarith
  · have hneg : q < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hq
    rw [abs_of_neg hneg, abs_le]
    constructor <;> nlinarith

theorem frame_strip_of_finite_comparisons (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o z : ℍ) (F : Finset Γ)
    (hz : ∀ a ∈ highTailFacets γ F, dist z o ≤ dist z (a • o)) :
    |(P⁻¹ • z).re - (P⁻¹ • o).re| ≤ |q| / 2 :=
  frame_strip_of_neighbours Γ P γ q hq hform o z
    (hz γ (mem_highTailFacets_self γ F)) (hz γ⁻¹ (mem_highTailFacets_inv γ F))

end WP.Geometry.HyperbolicDirichlet
