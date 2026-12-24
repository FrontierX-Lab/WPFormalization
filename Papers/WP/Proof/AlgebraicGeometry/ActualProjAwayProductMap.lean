import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A graded map commutes with the original homogeneous localization at a product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

/-- The actual coordinate ring map on the overlap of two homogeneous basic
opens agrees with the chart map followed by localization at the second denominator. -/
theorem actualAwayMap_gradedMap_comp (f : G →+*ᵍ H) {s t : A} {d e : ℕ}
    (hs : s ∈ G d) (ht : t ∈ G e) :
    (Away.map f (s * t)).comp (awayMap G (f := s) ht rfl) =
      (awayMap H (f := f s) (f.map_mem ht) (map_mul f s t)).comp (Away.map f s) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, z, hz, rfl⟩ := Away.mk_surjective G hs a
  simp only [RingHom.comp_apply, awayMap_mk, Away.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, map_mul, map_pow]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
