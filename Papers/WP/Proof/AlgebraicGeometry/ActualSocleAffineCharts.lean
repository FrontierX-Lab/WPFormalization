import Papers.WP.Proof.AlgebraicGeometry.ActualSocleAffineThickening

/-! Affine coordinates on a family from coordinates modulo the socle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable {e : A}

theorem chart_preimage_affine [IsAffine S] [IsAffine Z]
    {f : X₀ ⟶ T} {r : X₀ ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    {Q : T ⟶ S} {w : Spec (CommRingCat.of (A ⧸ Ideal.span {e})) ⟶ S}
    (p : IsPullback f r Q w) (z : Z ⟶ T) [IsOpenImmersion z] :
    IsAffineOpen (f ⁻¹ᵁ z.opensRange) := by
  have h := (IsPullback.of_hasPullback z f).paste_vert p
  let : IsAffineHom (pullback.snd z f ≫ r) :=
    MorphismProperty.of_isPullback h (inferInstanceAs (IsAffineHom (z ≫ Q)))
  let : IsAffine (pullback z f) := isAffine_of_isAffineHom (pullback.snd z f ≫ r)
  rw [← Scheme.Hom.opensRange_pullbackSnd]
  exact isAffineOpen_opensRange _

theorem chart_lift [IsLocalRing A]
    (he : e ≠ 0) (hs : e * e = 0) (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    {q : X ⟶ SA} [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {i : X₀ ⟶ X} {r : X₀ ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))
    {V : X₀.Opens} (hv : IsAffineOpen V) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B)
      (a : Spec (CommRingCat.of B) ⟶ X) (_ : IsOpenImmersion a),
      a ≫ q = Spec.algebraMap A B ∧ i ⁻¹ᵁ a.opensRange = V := by
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  obtain ⟨U, hU, eq⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let W : X.Opens := ⟨U, hU⟩
  have hw : i ⁻¹ᵁ W = V := SetLike.coe_injective eq
  have ha := affine_open_thickening he hs hm h (hw.symm ▸ hv : IsAffineOpen (i ⁻¹ᵁ W))
  let a := ha.fromSpec
  let : Algebra A Γ(X, W) := (Spec.preimage (a ≫ q)).hom.toAlgebra
  refine ⟨Γ(X, W), inferInstance, inferInstance, a, inferInstance, ?_, ?_⟩
  · exact (Spec.map_preimage (a ≫ q)).symm
  rw [show a.opensRange = W from ha.opensRange_fromSpec, hw]

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
