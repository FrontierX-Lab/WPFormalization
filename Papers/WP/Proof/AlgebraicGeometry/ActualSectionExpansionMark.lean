import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionCurve

/-! Expand any section of a pointed prestable curve, even at singular points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

private abbrev A (U : D.F.curve.affineOpens) := Γ(D.F.curve, U.val)
private abbrev I (U : D.F.curve.affineOpens) := D.point.ker.ideal U

omit [S.IsSeparated] in
theorem line (y : S) : ∃ U : D.F.curve.affineOpens, D.point y ∈ U.val ∧
    Nonempty (IdealDualCoefficientCokernel (I D U) ≃ₗ[A D U ⧸ I D U] A D U ⧸ I D U) :=
  actualNodalSection_lineNeighbourhood_exists _ _ D.section_eq D.nodal y

omit [S.IsSeparated] in
private def chart (y : S) := (D.line y).choose

omit [S.IsSeparated] in
private theorem covers (y : S) : ∃ z, D.point y ∈ (D.chart z).val :=
  ⟨y, (D.line y).choose_spec.1⟩

omit [S.IsSeparated] in
private def frame (y : S) : IdealDualCoefficientCokernel (I D (D.chart y)) ≃ₗ[
    A D (D.chart y) ⧸ I D (D.chart y)] A D (D.chart y) ⧸ I D (D.chart y) :=
  Classical.choice (D.line y).choose_spec.2

def mark : S ⟶ D.src := actualClosedMarkGlobalLift D.point D.chart D.covers D.frame

theorem contracts : D.mark ≫ D.down = D.point :=
  actualClosedMarkGlobalLift_contracts D.point D.chart D.covers D.frame

theorem mark_section : D.mark ≫ D.projection = 𝟙 _ := by
  rw [projection, ← Category.assoc, D.contracts, D.section_eq]

theorem restrict (U : D.F.curve.affineOpens)
    (e : IdealDualCoefficientCokernel (I D U) ≃ₗ[A D U ⧸ I D U] A D U ⧸ I D U) :
    (D.point ⁻¹ᵁ U.val).ι ≫ D.mark =
      actualClosedMarkToAffineProj D.point U e ≫ colimit.ι (actualAffineIdealDualProjDiagram
        D.point.ker) U :=
  actualClosedMarkGlobalLift_restrict D.point D.chart D.covers D.frame U e

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
