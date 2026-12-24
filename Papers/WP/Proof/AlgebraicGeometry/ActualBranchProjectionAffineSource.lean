import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionTarget

/-! Actual finite affine source over an open coordinate chart, with going down. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {A : Type} [CommRing A] {N T : Scheme.{0}}

theorem affine_source (j : N ⟶ T) [IsFinite j] (hj : GeneralizingMap j)
    (v : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion v] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B)
      (w : Spec (CommRingCat.of B) ⟶ N), IsOpenImmersion w ∧
      IsPullback w (Spec.algebraMap A B) j v ∧ Module.Finite A B ∧ Algebra.HasGoingDown A B := by
  let X := pullback j v
  let a := pullback.fst j v
  let b := pullback.snd j v
  have : IsAffine X := isAffine_of_isAffineHom b
  let B := Γ(X, ⊤)
  let f := Spec.preimage (X.isoSpec.inv ≫ b)
  let _ : Algebra A B := f.hom.toAlgebra
  have he : Spec.algebraMap A B = X.isoSpec.inv ≫ b := Spec.map_preimage _
  let w := X.isoSpec.inv ≫ a
  have hw : IsPullback w (Spec.algebraMap A B) j v := by
    rw [he]
    exact (IsPullback.of_hasPullback j v).of_iso' X.isoSpec.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [w, a]) (by simp [b]) (by simp) (by simp)
  have : IsFinite (Spec.algebraMap A B) := MorphismProperty.of_isPullback hw inferInstance
  refine ⟨B, inferInstance, inferInstance, w, inferInstance, hw, ?_, ?_⟩
  · exact (IsFinite.SpecMap_iff f).mp (show IsFinite (Spec.algebraMap A B) from inferInstance)
  · exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mpr
      (pull_generalizing hw hj)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
