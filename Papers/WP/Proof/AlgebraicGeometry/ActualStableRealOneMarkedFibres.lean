import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedPieces
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseSpace
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassNormalizedMarkedArrows

/-! Comparison of the complex fibres with the actual short cubics and their automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open WeierstrassProjective

def coeffs (b : Bool) (x : Model 1) : NonzeroMarkedShortCoefficients :=
  ⟨(if b then 1 else x 0, if b then x 0 else 1), by cases b <;> simp⟩

private abbrev first (b : Bool) : Polynomial ℂ := if b then 1 else Polynomial.X
private abbrev second (b : Bool) : Polynomial ℂ := if b then Polynomial.X else 1

def fibreIso (b : Bool) (x : Model 1) :
    complexStableOnePointOfCoefficients (coeffs b x) ≅
      cartesianStableFamily (normalized b).family (atPoint x) := by
  let q := Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0)
  let : Algebra (Polynomial ℂ) ℂ := q.toAlgebra
  let D := cartesianStableFamily (normalized b).family (atPoint x)
  have H : MarkedFamilyIso (toBase ℂ (q (first b)) (q (second b))) D.prestable.projection
      (fun _ : Fin 1 => mark ℂ (q (first b)) (q (second b))) D.prestable.marks :=
    ⟨projectiveCurveBaseChange (Polynomial ℂ) ℂ (first b) (second b),
      projectiveCurveBaseChange_toBase (Polynomial ℂ) ℂ (first b) (second b),
      fun _ => projectiveCurveBaseChange_mark (Polynomial ℂ) ℂ (first b) (second b)⟩
  have ha : q (first b) = (coeffs b x).val.1 := by cases b <;> simp [q, first, coeffs]
  have hb : q (second b) = (coeffs b x).val.2 := by cases b <;> simp [q, second, coeffs]
  rw [ha, hb] at H
  exact asIso (show complexStableOnePointOfCoefficients (coeffs b x) ⟶ D from H)

variable (f : Frame) (i j : Index normalized) (x y : Model 1)

def modelIso : (fullPieces f).curve i x ≅ complexStableOnePointOfCoefficients (coeffs i.1 x) := by
  let F := (normalized i.1).family
  let a : (fullPieces f).curve i x ⟶ cartesianStableFamily F (atPoint x ≫ 𝟙 X₁) :=
    iteratedCartesianMarkedIso F.prestable.projection (𝟙 X₁) (atPoint x)
      F.prestable.marks F.prestable.section_eq
  exact asIso a ≪≫ eqToIso (congrArg (cartesianStableFamily F) (Category.comp_id _)) ≪≫
    (fibreIso i.1 x).symm

def homEquiv : ((fullPieces f).curve i x ⟶ (fullPieces f).curve j y) ≃
    {u : ℂˣ // (u : ℂ) ^ 4 * (coeffs i.1 x).val.1 = (coeffs j.1 y).val.1 ∧
      (u : ℂ) ^ 6 * (coeffs i.1 x).val.2 = (coeffs j.1 y).val.2} :=
  (Iso.homCongr (modelIso f i x) (modelIso f j y)).trans
    (markedCubicIso_weightedUnitsEquiv
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
