import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalSectionExpansionOverBase
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Comparing the stabilized expansion with the original curve by its contraction fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

section Descent

variable {X A B S : Scheme.{0}}

private def descends (d : X ⟶ A) : Prop :=
  ∀ (Z : Scheme.{0}) (m : X ⟶ Z), (∀ x y, d x = d y → m x = m y) →
    ∃! u : A ⟶ Z, d ≫ u = m

private theorem cancelDescended (d : X ⟶ A) (hd : descends d)
    {Z : Scheme.{0}} {f g : A ⟶ Z} (e : d ≫ f = d ≫ g) : f = g := by
  obtain ⟨_, _, hu⟩ := hd Z (d ≫ f) (fun _ _ h => congrArg f h)
  exact (hu f rfl).trans (hu g e.symm).symm

private theorem compareDescended (d : X ⟶ A) (c : X ⟶ B) (p : A ⟶ S) (q : B ⟶ S)
    (m : S ⟶ X) (t : S ⟶ B) (hp : d ≫ p = c ≫ q) (hm : m ≫ c = t)
    (hd : descends d) (hc : descends c) :
    (∃! e : A ≅ B, d ≫ e.hom = c ∧ e.hom ≫ q = p ∧ (m ≫ d) ≫ e.hom = t) ↔
      ∀ x y, d x = d y ↔ c x = c y := by
  constructor
  · rintro ⟨e, ⟨he, _, _⟩, _⟩ x y
    rw [← he]
    change d x = d y ↔ e.hom (d x) = e.hom (d y)
    exact ⟨fun h => congrArg e.hom h, fun h => e.hom.homeomorph.injective h⟩
  · intro h
    obtain ⟨f, hf, huniq⟩ := hd B c (fun x y hxy => (h x y).mp hxy)
    obtain ⟨g, hg, _⟩ := hc A d (fun x y hxy => (h x y).mpr hxy)
    have fg : f ≫ g = 𝟙 A := by
      apply cancelDescended d hd
      rw [← Category.assoc, hf, hg, Category.comp_id]
    have gf : g ≫ f = 𝟙 B := by
      apply cancelDescended c hc
      rw [← Category.assoc, hg, hf, Category.comp_id]
    let e : A ≅ B := ⟨f, g, fg, gf⟩
    refine ⟨e, ⟨hf, ?_, ?_⟩, ?_⟩
    · change f ≫ q = p
      apply cancelDescended d hd
      rw [← Category.assoc, hf, hp]
    · change (m ≫ d) ≫ f = t
      rw [Category.assoc, hf, hm]
    · intro u hu
      exact Iso.ext (huniq u.hom hu.1)

private theorem fibresOfGeometric (d : X ⟶ A) (c : X ⟶ B) (r : X ⟶ S)
    (p : A ⟶ S) (hp : d ≫ p = r)
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (a b : Spec (CommRingCat.of K) ⟶ X),
      a ≫ r = b ≫ r → a ≫ d = b ≫ d → a ≫ c = b ≫ c)
    (x y : X) (hxy : d x = d y) : c x = c y := by
  obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := d) (g := d) x y hxy
  let W := pullback d d
  let k := W.residueField z
  let K := AlgebraicClosure k
  let t := IsLocalRing.closedPoint K
  let u := Spec.algebraMap k K ≫ W.fromSpecResidueField z
  have hu : u t = z := W.fromSpecResidueField_apply z (Spec.algebraMap k K t)
  let a := u ≫ pullback.fst d d
  let b := u ≫ pullback.snd d d
  have he : a ≫ d = b ≫ d := by
    unfold a b
    rw [Category.assoc u, pullback.condition, Category.assoc u]
  have hr : a ≫ r = b ≫ r := by
    rw [← hp, ← Category.assoc, ← Category.assoc b, he]
  have ha : a t = x := (congrArg (pullback.fst d d) hu).trans hx
  have hb : b t = y := (congrArg (pullback.snd d d) hu).trans hy
  have eq : c (a t) = c (b t) :=
    congrArg (fun f : Spec (CommRingCat.of K) ⟶ B => f t) (H K a b hr he)
  rwa [ha, hb] at eq

end Descent

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev expanded := actualMarkedFamilyOfUniversalSection F s
local notation "imageCurve" =>
  actualForgetOnlyMarkCanonicalAffineGlued ground (expanded F s) h
local notation "imageMap" =>
  actualForgetOnlyMarkCanonicalAffineGluedComparison ground (expanded F s) h
local notation "imageProj" =>
  actualForgetOnlyMarkCanonicalAffineGluedProjection ground (expanded F s) h
local notation "originalMap" => actualUniversalExpansionToOriginal F s

include hs in
/-- Stabilizing the expansion recovers the original pointed curve uniquely
exactly when the two contractions identify the same pairs of points. -/
theorem actualUniversalExpansionComparison_iff :
    (∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = originalMap ∧ e.hom ≫ F.prestable.projection = imageProj ∧
      ((expanded F s).prestable.marks 0 ≫ imageMap) ≫ e.hom = s) ↔
      ∀ x y, imageMap x = imageMap y ↔ originalMap x = originalMap y := by
  refine compareDescended imageMap originalMap imageProj F.prestable.projection
    ((expanded F s).prestable.marks 0) s ?_ (actualUniversalExpansionToOriginal_mark F s) ?_ ?_
  · exact (actualForgetOnlyMarkCanonicalAffineGluedComparison_over ground (expanded F s) h).trans
      (actualUniversalExpansionToOriginal_over F s hs).symm
  · intro Z m hm
    exact actualForgetOnlyMarkCanonicalGlued_existsUnique_desc ground (expanded F s) h m hm
  · intro Z m hm
    exact actualUniversalExpansionToOriginal_existsUnique_desc F s hs m hm

include hs in
/-- It suffices to compare geometric points on the same geometric fibre.
No reducedness of the original base is required. -/
theorem actualUniversalExpansionComparison_geometric_iff :
    (∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = originalMap ∧ e.hom ≫ F.prestable.projection = imageProj ∧
      ((expanded F s).prestable.marks 0 ≫ imageMap) ≫ e.hom = s) ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K]
        (a b : Spec (CommRingCat.of K) ⟶ (expanded F s).prestable.curve),
        a ≫ (expanded F s).prestable.projection = b ≫ (expanded F s).prestable.projection →
        (a ≫ imageMap = b ≫ imageMap ↔ a ≫ originalMap = b ≫ originalMap) := by
  constructor
  · rintro ⟨e, ⟨he, _, _⟩, _⟩ K _ _ a b _
    rw [← he, ← Category.assoc a, ← Category.assoc b]
    exact (cancel_mono e.hom).symm
  · intro H
    apply (actualUniversalExpansionComparison_iff ground F s hs h).mpr
    intro x y
    exact ⟨fibresOfGeometric imageMap originalMap (expanded F s).prestable.projection imageProj
      (actualForgetOnlyMarkCanonicalAffineGluedComparison_over ground (expanded F s) h)
      (fun K _ _ a b hab => (H K a b hab).mp) x y,
      fibresOfGeometric originalMap imageMap (expanded F s).prestable.projection
        F.prestable.projection
        (actualUniversalExpansionToOriginal_over F s hs)
        (fun K _ _ a b hab => (H K a b hab).mpr) x y⟩

end WP.AlgebraicGeometry.MarkedCurves
