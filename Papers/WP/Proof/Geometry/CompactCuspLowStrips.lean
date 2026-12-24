import Papers.WP.Proof.Geometry.PrimitiveTailFrontier
import Papers.WP.Proof.Geometry.DirichletCuspStrip

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The closed original quarter-displacement sublevel is exactly the raw
closed eighth-cusp horoball in either real signed frame. -/
theorem closedCuspLift_height_iff (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (z : ℍ) :
    z ∈ closedCuspLift Γ γ ↔ |q| / (2 * Real.sinh (1 / 8)) ≤ (P⁻¹ • z).im := by
  have h := parabolic_closed_displacement_coordinate_height P γ q hform hq
    (1 / 8) (by norm_num) z
  change dist z ((γ : SL(2, ℝ)) • z) ≤ 1 / 4 ↔ _
  rw [show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num, h]
  change Real.log (|q| / (2 * Real.sinh (1 / 8))) ≤ Real.log (P⁻¹ • z).im ↔ _
  exact Real.log_le_log_iff (by positivity) (P⁻¹ • z).im_pos

/-- An actual compact rectangle upstairs, retaining its original position
and signed frame. It is not a presumed compact cusp collar. -/
def cuspLowRectangle (P : SL(2, ℝ)) (q : ℝ) (o : ℍ) (Y : ℝ) : Set ℍ :=
  (cuspCoordinates P).symm ''
    (Icc ((P⁻¹ • o).re - |q| / 2) ((P⁻¹ • o).re + |q| / 2) ×ˢ
      Icc (Real.log (|q| / (2 * Real.sinh (1 / 8)))) (Real.log Y))

theorem isCompact_cuspLowRectangle (P : SL(2, ℝ)) (q : ℝ) (o : ℍ) (Y : ℝ) :
    IsCompact (cuspLowRectangle P q o Y) :=
  (isCompact_Icc.prod isCompact_Icc).image (cuspCoordinates P).symm.continuous

theorem cell_closedCusp_low_subset_rectangle (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o : ℍ) (Y : ℝ) :
    dirichletCell Γ o ∩ closedCuspLift Γ γ ∩ {z : ℍ | (P⁻¹ • z).im ≤ Y} ⊆
      cuspLowRectangle P q o Y := by
  rintro z ⟨⟨hzD, hzH⟩, hzY⟩
  have hx := dirichletCell_frame_strip Γ P γ q hq hform o z hzD
  rw [abs_le] at hx
  have hy := (closedCuspLift_height_iff Γ γ P q hq hform z).mp hzH
  refine ⟨cuspCoordinates P z, ?_, (cuspCoordinates P).symm_apply_apply z⟩
  refine ⟨⟨by change _ ≤ (P⁻¹ • z).re; linarith [hx.1],
    by change (P⁻¹ • z).re ≤ _; linarith [hx.2]⟩, ?_⟩
  change Real.log (|q| / (2 * Real.sinh (1 / 8))) ≤ Real.log (P⁻¹ • z).im ∧
    Real.log (P⁻¹ • z).im ≤ Real.log Y
  exact ⟨Real.log_le_log (by positivity) hy, Real.log_le_log (P⁻¹ • z).im_pos hzY⟩

end WP.Geometry.HyperbolicDirichlet
