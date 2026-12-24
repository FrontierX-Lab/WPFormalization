import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts

/-! Finite projections to the original projective line are preserved
under arbitrary affine Cartesian change of coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)

variable {K R T : Type} [Field K] [CommRing R] [CommRing T]

private theorem relativeBasePoint_comp (ρ : Polynomial K →+* R) (u : S T ⟶ S R) :
    u ≫ basePoint K R ρ = basePoint K T ((Spec.preimage u).hom.comp ρ) := by
  calc
    _ = Spec.map (Spec.preimage u) ≫ basePoint K R ρ := by rw [Spec.map_preimage]
    _ = _ := by
      rw [basePoint, ← Spec.map_comp]
      rfl

set_option maxHeartbeats 1000000 in
-- Keep the source and the projective line over the same affine Cartesian base map.
/-- Base change of an actual finite relative projection, with the
coefficient map and the projection to the new ground explicitly identified. -/
theorem exists_actualFiniteProjection_baseChange
    {X Y : Scheme.{0}} {p : Y ⟶ S T} {q : X ⟶ S R}
    {u : S T ⟶ S R} {i : Y ⟶ X} (H : IsPullback i p q u)
    {ρ : Polynomial K →+* R} (f : X ⟶ Line K R ρ) [IsFinite f]
    (hf : f ≫ toBase K R ρ = q) :
    let σ := (Spec.preimage u).hom.comp ρ
    ∃ e : Y ⟶ Line K T σ, IsFinite e ∧ e ≫ toBase K T σ = p := by
  let r := toBase K R ρ
  let σ := (Spec.preimage u).hom.comp ρ
  let b := basePoint K R ρ
  have H₀ : IsPullback i p (f ≫ r) u := by rw [show f ≫ r = q from hf]; exact H
  have H₁ : IsPullback (pullback.fst r u ≫ toLine K R ρ) (pullback.snd r u)
      (lineStructureMorphism K) (basePoint K T σ) := by
    rw [← relativeBasePoint_comp ρ u]
    exact (IsPullback.of_hasPullback r u).paste_horiz
      (IsPullback.of_hasPullback (lineStructureMorphism K) b)
  let a := actualBaseChangedRelativeMap f r u
  let : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_actualBaseChangedRelativeMap f r u).flip inferInstance
  let e := H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom
  refine ⟨e, inferInstanceAs (IsFinite (H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom)), ?_⟩
  change (H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom) ≫
    pullback.snd (lineStructureMorphism K) (basePoint K T σ) = p
  rw [Category.assoc, Category.assoc, H₁.isoPullback_hom_snd,
    show a ≫ pullback.snd r u = _ from actualBaseChangedRelativeMap_snd f r u,
    H₀.isoPullback_hom_snd]

end WP.AlgebraicGeometry.MarkedCurves
