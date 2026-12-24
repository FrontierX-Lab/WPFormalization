import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily
import Papers.WP.Proof.Local.WeilPetersson.ShiftedCohomologicalVolume

/-! The exact geometric comparison of the actual WP masses with
the shifted class integrals supplies the frozen volume polynomial. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open WP WP.External

namespace WP.V5.GenuineChildCut

/-- Construct the literal original WP geometry using its actual fixed
orbifold measures and the geometric shifted-class comparison. -/
def actualWeilPeterssonGeometryOfCohomologicalComparison {P : PsiTheory}
    (I : IntersectionRealization.{0} P)
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
      let D := I.classes g n
      (actualWPModuliMeasure g n L univ).toReal =
        D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
          (dimension g n).factorial) :
    WeilPeterssonGeometry.{0, 0} P :=
  actualWeilPeterssonGeometryOfVolumeComparison I (fun g n L st hL =>
    (h g n L st hL).trans (physical_shifted_class_integral_eq_boundary_polynomial
      (I.classes g n) st L))

end WP.V5.GenuineChildCut
