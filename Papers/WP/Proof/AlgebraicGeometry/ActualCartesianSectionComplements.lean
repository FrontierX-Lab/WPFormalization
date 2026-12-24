import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Actual complements are transported by the literal Cartesian section square. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X : Scheme.{0}} {n : ℕ} (q : X ⟶ S) (b : T ⟶ S)
  (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ q = 𝟙 S)

/-- The original image of a pulled-back marked section is the inverse image
of the original section under the actual curve projection. -/
theorem actualCartesianMark_range (i : Fin n) :
    Set.range (cartesianMarks q b s hs i) = (pullback.fst q b) ⁻¹' Set.range (s i) := by
  let a := cartesianMarks q b s hs i
  have hOuter : IsPullback (a ≫ pullback.snd q b) b b (s i ≫ q) := by
    rw [cartesianMarks_snd, hs]
    exact IsPullback.id_horiz b
  have H : IsPullback a b (pullback.fst q b) (s i) :=
    hOuter.of_right (cartesianMarks_fst q b s hs i) (IsPullback.of_hasPullback q b).flip
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback H.flip (Set.univ : Set S)

/-- The actual open complement of a marked image pulls back to the actual
open complement of the Cartesian marked image. -/
theorem actualCartesianMark_complement (i : Fin n) [IsClosedImmersion (s i)]
    [IsClosedImmersion (cartesianMarks q b s hs i)] :
    (pullback.fst q b) ⁻¹ᵁ actualSectionComplement (s i) =
      actualSectionComplement (cartesianMarks q b s hs i) := by
  ext x
  change (pullback.fst q b x ∉ Set.range (s i)) ↔ x ∉ Set.range (cartesianMarks q b s hs i)
  rw [actualCartesianMark_range]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
