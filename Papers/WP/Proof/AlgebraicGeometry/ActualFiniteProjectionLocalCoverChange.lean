import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleTupleLift

/-! The existence of a finite projection after a local faithfully flat
extension is preserved when the original scheme is changed to another
local ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)

/-- A finite projection of the actual scheme after a single faithfully
flat local extension. No finiteness requirement is imposed on that extension. -/
def ActualFiniteProjectionAfterLocalCover {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ S R) : Prop :=
  ∃ (T : CommRingCat.{0}) (_ : IsLocalRing T) (t : Spec T ⟶ S R),
    (Spec.preimage t).hom.FaithfullyFlat ∧
      ∃ (ρ : Polynomial ℚ →+* T) (f : pullback q t ⟶ Line ℚ T ρ),
        IsFinite f ∧ f ≫ toBase ℚ T ρ = pullback.snd q t

variable {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R]

/-- Over a local scheme, an actual closed-fibre stalk of the changed
flat cover gives a faithfully flat local extension of the new ground. -/
theorem exists_actualLocalFlatCover_refinement {T : Scheme.{0}}
    (a : S R ⟶ S A) (t : T ⟶ S A) [Flat t] [Surjective t] :
    ∃ (B : CommRingCat.{0}) (_ : IsLocalRing B) (b : Spec B ⟶ S R) (u : Spec B ⟶ T),
      (Spec.preimage b).hom.FaithfullyFlat ∧ b ≫ a = u ≫ t := by
  let Y := pullback a t
  let r := pullback.fst a t
  let s := pullback.snd a t
  let : Flat r := inferInstanceAs (Flat (pullback.fst a t))
  let : Surjective r := inferInstanceAs (Surjective (pullback.fst a t))
  obtain ⟨y, hy⟩ := r.surjective (IsLocalRing.closedPoint R)
  let j := Y.fromSpecStalk y
  refine ⟨Y.presheaf.stalk y, inferInstance, actualClosedFibreStalkBase r y, j ≫ s,
    actualClosedFibreStalkBase_faithfullyFlat r y hy, ?_⟩
  change (j ≫ r) ≫ a = (j ≫ s) ≫ t
  rw [Category.assoc, Category.assoc, show r ≫ a = s ≫ t from pullback.condition]

/-- The changed finite projection is still defined on an actual local
faithfully flat extension; the map to the original local model may be arbitrary. -/
theorem ActualFiniteProjectionAfterLocalCover.baseChange
    {X Y : Scheme.{0}} {q : X ⟶ S A} {p : Y ⟶ S R} {i : Y ⟶ X} {a : S R ⟶ S A}
    (hf : ActualFiniteProjectionAfterLocalCover q) (H : IsPullback i p q a) :
    ActualFiniteProjectionAfterLocalCover p := by
  obtain ⟨T, _, t, ht, ρ, f, hfin, he⟩ := hf
  have ht' : Flat t ∧ Surjective t := by
    have h := (flat_and_surjective_SpecMap_iff (Spec.preimage t)).mpr ht
    rwa [Spec.map_preimage] at h
  let : Flat t := ht'.1
  let : Surjective t := ht'.2
  let : IsFinite f := hfin
  obtain ⟨B, hB, b, u, hff, hcomm⟩ := exists_actualLocalFlatCover_refinement a t
  let H₀ := IsPullback.of_hasPullback q t
  have H₁ : IsPullback (pullback.fst p b ≫ i) (pullback.snd p b) q (u ≫ t) := by
    rw [← hcomm]
    exact (IsPullback.of_hasPullback p b).paste_horiz H
  obtain ⟨e, hFinite, hOver⟩ := exists_actualFiniteProjection_baseChange (H₁.of_right' H₀) f he
  exact ⟨B, hB, b, hff, (Spec.preimage u).hom.comp ρ, e, hFinite, hOver⟩

end WP.AlgebraicGeometry.MarkedCurves
