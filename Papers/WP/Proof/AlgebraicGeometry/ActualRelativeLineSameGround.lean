import Papers.WP.Proof.Geometry.RelativeProjectiveLineStandardMark

/-! The original relative lines with the same affine ground have the
same two polynomial charts and the same Laurent overlap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L R : Type} [Field K] [Field L] [CommRing R]
    (ρ : Polynomial K →+* R) (σ : Polynomial L →+* R)

private theorem sameGroundCharts_compatible : ∀ b c : Bool,
    pullback.fst (polynomialChart K R ρ b) (polynomialChart K R ρ c) ≫
      polynomialChart L R σ b = pullback.snd _ _ ≫ polynomialChart L R σ c := by
  intro b c
  cases b <;> cases c
  · rw [show pullback.fst (polynomialChart K R ρ false) (polynomialChart K R ρ false) =
      pullback.snd _ _ from (cancel_mono _).mp pullback.condition]
  · exact WP.Geometry.NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (overlap_isPullback K R ρ).flip (overlap_square L R σ)
  · exact WP.Geometry.NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (overlap_isPullback K R ρ) (overlap_square L R σ).symm
  · rw [show pullback.fst (polynomialChart K R ρ true) (polynomialChart K R ρ true) =
      pullback.snd _ _ from (cancel_mono _).mp pullback.condition]

private def sameGroundLineHom : Line K R ρ ⟶ Line L R σ :=
  (twoChartCover K R ρ).glueMorphisms (polynomialChart L R σ) (sameGroundCharts_compatible ρ σ)

private theorem sameGroundLineHom_chart (b : Bool) :
    polynomialChart K R ρ b ≫ sameGroundLineHom ρ σ = polynomialChart L R σ b :=
  (twoChartCover K R ρ).ι_glueMorphisms _ _ b

/-- On the same actual affine ground, the two original projective-line
constructions are isomorphic through their original polynomial charts. -/
def actualRelativeLine_sameGroundIso : Line K R ρ ≅ Line L R σ where
  hom := sameGroundLineHom ρ σ
  inv := sameGroundLineHom σ ρ
  hom_inv_id := by
    apply (twoChartCover K R ρ).hom_ext
    intro b
    change polynomialChart K R ρ b ≫ _ = polynomialChart K R ρ b ≫ _
    rw [← Category.assoc, sameGroundLineHom_chart, sameGroundLineHom_chart, Category.comp_id]
  inv_hom_id := by
    apply (twoChartCover L R σ).hom_ext
    intro b
    change polynomialChart L R σ b ≫ _ = polynomialChart L R σ b ≫ _
    rw [← Category.assoc, sameGroundLineHom_chart, sameGroundLineHom_chart, Category.comp_id]

/-- The same-ground comparison is the identity on both original polynomial charts. -/
@[reassoc]
theorem actualRelativeLine_sameGroundIso_chart (b : Bool) :
    polynomialChart K R ρ b ≫ (actualRelativeLine_sameGroundIso ρ σ).hom =
      polynomialChart L R σ b :=
  sameGroundLineHom_chart ρ σ b

/-- The same-ground comparison commutes with the original projection. -/
@[reassoc]
theorem actualRelativeLine_sameGroundIso_over :
    (actualRelativeLine_sameGroundIso ρ σ).hom ≫ toBase L R σ = toBase K R ρ := by
  apply (twoChartCover K R ρ).hom_ext
  intro b
  change polynomialChart K R ρ b ≫ _ = polynomialChart K R ρ b ≫ _
  rw [← Category.assoc, actualRelativeLine_sameGroundIso_chart, polynomialChart_ground,
    polynomialChart_ground]

/-- All original ordered marks are preserved by the same-ground comparison. -/
@[reassoc]
theorem actualRelativeLine_sameGroundIso_mark (i : Fin 3) :
    originalRelativeMark K (basePoint K R ρ) i ≫ (actualRelativeLine_sameGroundIso ρ σ).hom =
      originalRelativeMark L (basePoint L R σ) i := by
  have h (b : Bool) (r : R) :
      chartMark K R ρ b r ≫ (actualRelativeLine_sameGroundIso ρ σ).hom = chartMark L R σ b r := by
    simp only [chartMark, Category.assoc, actualRelativeLine_sameGroundIso_chart]
  rw [originalRelativeMark_charts, originalRelativeMark_charts]
  fin_cases i
  · exact h false 0
  · exact h false 1
  · exact h true 0

end WP.AlgebraicGeometry.MarkedCurves
