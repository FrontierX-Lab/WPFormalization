import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasChoice

/-! The exact comparison of affine overlap sections assembles the actual
original and scalar-extended canonical module atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
  (g : Y ⟶ X) (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
  (hOpen : ∀ y, g ⁻¹ᵁ (F (g y)).originalOpen = (G y).originalOpen)

private abbrev oldOverlap (y z : Y) := (F (g y)).originalOpen ⊓ (F (g z)).originalOpen
private abbrev newOverlap (y z : Y) := (G y).originalOpen ⊓ (G z).originalOpen

include hOpen in
private theorem preimageOverlap (y z : Y) :
    g ⁻¹ᵁ oldOverlap g F y z = newOverlap G y z :=
  congrArg₂ (· ⊓ ·) (hOpen y) (hOpen z)

include hOpen in
private theorem preimage_leLeft (y z : Y) :
    g ⁻¹ᵁ oldOverlap g F y z ≤ (G y).originalOpen :=
  (g.preimage_mono inf_le_left).trans (hOpen y).le

include hOpen in
private theorem preimage_leRight (y z : Y) :
    g ⁻¹ᵁ oldOverlap g F y z ≤ (G z).originalOpen :=
  (g.preimage_mono inf_le_right).trans (hOpen z).le

variable [X.IsSeparated] [Y.IsSeparated]

/-- The true pullback comparison of the actual affine overlap coefficients
gives a single inverse-image isomorphism of the canonical atlases. -/
def actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions
    (hTransition : ∀ y z : Y, ∀ hV : IsAffineOpen (g ⁻¹ᵁ oldOverlap g F y z),
      g.app (oldOverlap g F y z) (actualCanonicalModuleIndexedTransition F (g y) (g z)) =
        ((G z).transition (G y) hV (preimage_leRight g F G hOpen y z)
          (preimage_leLeft g F G hOpen y z) : Γ(Y, g ⁻¹ᵁ oldOverlap g F y z))) :
    (Scheme.Modules.pullback g).obj (actualCanonicalModuleAtlasLine F) ≅
      actualCanonicalModuleAtlasLine G := by
  apply actualCanonicalModuleAtlasLine_pullback_of_frames F g G hOpen
  intro y z
  have hnew : IsAffineOpen (newOverlap G y z) :=
    (G y).originalOpen_isAffine.inf (G z).originalOpen_isAffine
  have hV : IsAffineOpen (g ⁻¹ᵁ oldOverlap g F y z) :=
    (preimageOverlap g F G hOpen y z).symm ▸ hnew
  have hsub : newOverlap G y z ≤ g ⁻¹ᵁ oldOverlap g F y z :=
    (preimageOverlap g F G hOpen y z).ge
  change (Y.presheaf.map (homOfLE hsub).op)
      (g.app (oldOverlap g F y z) (actualCanonicalModuleIndexedTransition F (g y) (g z))) = _
  rw [hTransition y z hV]
  exact (G z).transition_restrict (G y) hV hnew (preimage_leRight g F G hOpen y z)
    (preimage_leLeft g F G hOpen y z) hsub

end WP.AlgebraicGeometry.MarkedCurves
