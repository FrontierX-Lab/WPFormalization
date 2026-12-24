import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjChart

/-! Evaluation on the true degree-zero localization commutes with a
graded comparison when the original coordinate maps commute on homogeneous elements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {σ τ : Type} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

/-- Evaluate an original homogeneous fraction by the coefficient ring in
which its actual denominator is invertible. -/
def actualHomogeneousAwayEvaluation (r : A →+* C) (s : A) (hs : IsUnit (r s)) : Away G s →+* C :=
  (Localization.awayLift r s hs).comp (algebraMap (Away G s) (Localization.Away s))

/-- The coefficient calculation on a genuine homogeneous fraction. -/
theorem actualHomogeneousAwayEvaluation_mk (r : A →+* C) (s : A) (hs : IsUnit (r s))
    {d : ℕ} (h : s ∈ G d) (m : ℕ) (a : A) (ha : a ∈ G (m • d))
    (y : C) (hy : r s * y = 1) :
    actualHomogeneousAwayEvaluation (G := G) r s hs (Away.mk G h m a ha) = r a * y ^ m := by
  change Localization.awayLift r s hs (Localization.mk a ⟨s ^ m, m, rfl⟩) = _
  exact Localization.awayLift_mk r s a y hy m

/-- The evaluations commute on all actual homogeneous fractions provided
their homogeneous numerator and denominator coefficients commute. -/
theorem actualHomogeneousAwayEvaluation_natural
    (φ : G →+*ᵍ H) (r : A →+* C) (t : B →+* D) (v : C →+* D)
    (a : A) {d : ℕ} (ha : a ∈ G d) (hu : IsUnit (r a))
    (h : ∀ (n : ℕ) (x : A), x ∈ G n → t (φ x) = v (r x)) :
    let hu' : IsUnit (t (φ a)) := (h d a ha).symm ▸ hu.map v
    (actualHomogeneousAwayEvaluation (G := H) t (φ a) hu').comp (Away.map φ a) =
      v.comp (actualHomogeneousAwayEvaluation (G := G) r a hu) := by
  intro hu'
  apply RingHom.ext
  intro x
  obtain ⟨m, z, hz, rfl⟩ := Away.mk_surjective G ha x
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hy' : t (φ a) * v y = 1 := by
    rw [h d a ha, ← v.map_mul, hy, v.map_one]
  rw [RingHom.comp_apply, Away.map_mk,
    actualHomogeneousAwayEvaluation_mk t (φ a) hu' (φ.map_mem ha) m (φ z) (φ.map_mem hz) _ hy',
    RingHom.comp_apply, actualHomogeneousAwayEvaluation_mk r a hu ha m z hz y hy,
    v.map_mul, v.map_pow, h _ _ hz]

end WP.AlgebraicGeometry
