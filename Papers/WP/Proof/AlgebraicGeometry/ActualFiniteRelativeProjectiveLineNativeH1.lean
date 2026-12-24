import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference

/-! The actual affine Laurent cover computes native first cohomology
for a finite source over the original relative projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R} {X : Scheme.{0}}
  (f : X ⟶ Line K R ρ) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]

private abbrev q := f ≫ toBase K R ρ
private abbrev G := (affineGroundModuleSheafFunctor (q f)).obj M
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange
private abbrev V (i : Fin 2) := U f (decide (i = 1))

omit [IsFinite f] in
private theorem frameCover : iSup (V f) = ⊤ := by
  have h : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x)
  cases i
  · exact Opens.mem_iSup.mpr ⟨0, hi⟩
  · exact Opens.mem_iSup.mpr ⟨1, hi⟩

/-- The literal overlap difference quotient computes native H¹ over the
actual arbitrary affine ground, even for nonreduced coefficient rings. -/
def actualFiniteRelativeProjectiveLine_twoOpenDifferenceEquivNativeH1 :
    ((G f M).obj.obj (op (U f false ⊓ U f true)) ⧸
      LinearMap.range (actualTwoOpenDifference (G f M) (U f))) ≃ₗ[R]
      actualNativeAffineModuleCohomology (q f) M 1 :=
  actualTwoOpenCechQuotientEquivH1 (G f M) (U f) ≪≫ₗ
    actualAffineModuleCechH1LinearEquivNative (q f) M (V f)
      (fun i => (isAffineOpen_opensRange (polynomialChart K R ρ (decide (i = 1)))).preimage f)
      (frameCover f)

/-- Native H¹ of a genuinely framed line on the original finite relative source
is finite over its actual arbitrary affine ground. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_nativeH1_finite
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) : Module.Finite R (actualNativeAffineModuleCohomology (q f) M 1) := by
  let : Module.Finite R ((G f M).obj.obj (op (U f false ⊓ U f true)) ⧸
    LinearMap.range (actualTwoOpenDifference (G f M) (U f))) :=
    actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient f M O F hO
  let e := actualFiniteRelativeProjectiveLine_twoOpenDifferenceEquivNativeH1 f M
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end WP.AlgebraicGeometry.ProjectiveH1
