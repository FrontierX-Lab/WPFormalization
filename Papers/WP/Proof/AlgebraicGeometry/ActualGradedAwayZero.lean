import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality

/-! Actual homogeneous localizations preserve the degree-zero restriction of a graded ring map. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Restrict the exact degree-zero coordinate along the same homogeneous chart map. -/
theorem actualAwayMap_fromZeroRingHom {B C σ τ : Type} [CommRing B] [CommRing C]
    [SetLike σ B] [SetLike τ C] [AddSubgroupClass σ B] [AddSubgroupClass τ C]
    {E : ℕ → σ} {F : ℕ → τ} [GradedRing E] [GradedRing F] (f : E →+*ᵍ F)
    {r : B} {n : ℕ} (hr : r ∈ E n) (a : E 0) :
    Away.map f r (fromZeroRingHom E _ a) =
      fromZeroRingHom F _ (mapGradedDegreeZero f a) := by
  have asFraction {A U : Type} [CommRing A] [SetLike U A] [AddSubgroupClass U A]
      {G : ℕ → U} [GradedRing G] {b : A} (hb : b ∈ G n) (x : G 0) :
      fromZeroRingHom G (Submonoid.powers b) x = Away.mk G hb 0 x.val (by simp) := by
    apply HomogeneousLocalization.val_injective
    simp [fromZeroRingHom, Away.val_mk]
    rfl
  rw [asFraction hr, Away.map_mk]
  exact (asFraction (b := f r) (f.map_mem hr) (mapGradedDegreeZero f a)).symm

end WP.AlgebraicGeometry.MarkedCurves
