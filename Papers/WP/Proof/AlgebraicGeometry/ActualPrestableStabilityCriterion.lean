import Papers.WP.Proof.AlgebraicGeometry.ActualPrestablePositiveStability
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveGenericSpread

/-! Stability of any affine base change via the original finite logarithmic atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open ValuedPower PositiveTest

variable {R : Type} [CommRing R] {g m : ℕ}
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g m)

variable (A : LogarithmicFiniteFrames F)

abbrev opens (i : Fin A.size) : F.curve.Opens := (A.opens i).val

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3000000 in
-- The two constructions use the same line on the literal pulled family.
theorem stable_iff_cover {S : Type} [CommRing S] [Algebra ℂ S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (hr : 2 < 2 * g + m) :
    HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F f) ↔
      ActualPositivePowerCover (opens F A) (frameCoeff (opens F A) A.frame)
        (pullback.fst F.projection f) := by
  let v := pullback.fst F.projection f
  let G := cartesianPrestableFamily F f
  let O := opens F A
  let V := fun i => v ⁻¹ᵁ O i
  have hO : iSup O = ⊤ := A.covers
  have hV : iSup V = ⊤ := v.iSup_preimage_eq_top hO
  let e := canonicalLogarithmicLine_baseChangeIso F f
  let B := actualRankOneFrame_pullback O A.frame v e hO
  have hB : frameCoeff V B = actualZariskiGluedLine_restrictTransition O
      (frameCoeff O A.frame) v := actualRankOneFrame_pullback_transition O A.frame v e hO
  have hEq : ActualPositivePowerCover O (frameCoeff O A.frame) v ↔ Positive V B := by
    unfold ActualPositivePowerCover Positive
    rw [hB]
  refine Iff.trans ?_ hEq.symm
  constructor
  · intro h
    let _ : IsAffineHom v := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback F.projection f).flip (inferInstanceAs (IsAffineHom f))
    let H : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g m := ⟨G, h⟩
    let D : ActualStableLogarithmicFiniteFramesArbitraryBase H :=
      ⟨A.size, fun i => ⟨V i, (A.opens i).property.preimage v⟩, hV, B⟩
    exact actualStableComplexLogarithmicProj_affinePositiveCover H D hr
  · exact stable_of_positive G hr V B hV

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
