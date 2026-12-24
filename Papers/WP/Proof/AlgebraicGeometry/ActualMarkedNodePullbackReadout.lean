import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionCoefficientChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization

/-! The actual standard marked node after a given affine change of coefficient scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

local instance actualNodePullbackReadoutOriginalRing {K : Type} [CommRing K] (x y : K) : CommRing (OriginalRing x y) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K (x * y)))

variable {B C : Type} [CommRing B] [CommRing C] (ρ : B →+* C) (u w : B)

private abbrev m := relativeAffineNodeProjection (u * w)
private abbrev v := Spec.map (CommRingCat.ofHom ρ)
private abbrev X := Spec (CommRingCat.of (OriginalRing (ρ u) (ρ w)))
private abbrev s₀ := Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom)
private abbrev s₁ := Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom)
private abbrev a := Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w))
private abbrev p := relativeAffineNodeProjection (ρ u * ρ w)

private theorem actualMarkedNodeCartesian : IsPullback (a ρ u w) (p ρ u w) (m u w) (v ρ) :=
  originalCoefficientChange_isPullback ρ u w

/-- The pulled-back standard node is its actual nodal quotient with the
original marking coordinates mapped through the same coefficients. -/
def actualMarkedNodePullbackIso : pullback (m u w) (v ρ) ≅ X ρ u w :=
  (actualMarkedNodeCartesian ρ u w).isoPullback.symm

/-- The same comparison remains over the original changed coefficient scheme. -/
theorem actualMarkedNodePullbackIso_snd :
    (actualMarkedNodePullbackIso ρ u w).hom ≫ p ρ u w = pullback.snd (m u w) (v ρ) :=
  (actualMarkedNodeCartesian ρ u w).isoPullback_inv_snd

/-- The actual common section pulls back to the identical two marked values in
its scalar-changed standard node. -/
theorem actualMarkedNodePullbackIso_mark
    (s : Spec (CommRingCat.of C) ⟶ pullback (m u w) (v ρ))
    (h₁ : s ≫ pullback.fst _ _ = v ρ ≫ s₀ u w) (h₂ : s ≫ pullback.snd _ _ = 𝟙 _) :
    s ≫ (actualMarkedNodePullbackIso ρ u w).hom = s₁ ρ u w := by
  let d := actualMarkedNodePullbackIso ρ u w
  let h := actualMarkedNodeCartesian ρ u w
  let k := s₁ ρ u w
  have hk : k ≫ a ρ u w = v ρ ≫ s₀ u w := by
    change Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w)) =
        Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (originalMark_coefficientChange ρ u w))
  have hk' : k ≫ p ρ u w = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap C (OriginalRing (ρ u) (ρ w)))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (originalMark (ρ u) (ρ w)).commutes
  apply (cancel_mono d.inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, show d.inv ≫ pullback.fst _ _ = a ρ u w from h.isoPullback_hom_fst, h₁, hk]
  · rw [Category.assoc, show d.inv ≫ pullback.snd _ _ = p ρ u w from h.isoPullback_hom_snd, h₂, hk']

end WP.AlgebraicGeometry
