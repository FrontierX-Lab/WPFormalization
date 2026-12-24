import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso

/-! The contravariant Proj maps of genuine grading-preserving isomorphisms
respect the reverse and identity comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

/-- Reversing the original ring comparison reverses its actual Proj isomorphism. -/
theorem projectiveIsoOfDegreeAgreement_symm (e : A ≃+* B)
    (he : ∀ n x, e x ∈ H n ↔ x ∈ G n)
    (hf : ∀ n y, e.symm y ∈ G n ↔ y ∈ H n) :
    projectiveIsoOfDegreeAgreement e.symm hf = (projectiveIsoOfDegreeAgreement e he).symm := by
  apply Iso.ext
  rfl

/-- The identity on the original graded ring acts as the identity on its Proj. -/
theorem projectiveIsoOfDegreeAgreement_refl (he : ∀ n x, (RingEquiv.refl A) x ∈ G n ↔ x ∈ G n) :
    projectiveIsoOfDegreeAgreement (RingEquiv.refl A) he = Iso.refl (Proj G) := by
  apply Iso.ext
  change Proj.map (GradedRingHom.id G) _ = 𝟙 (Proj G)
  exact Proj.map_id

end WP.AlgebraicGeometry
