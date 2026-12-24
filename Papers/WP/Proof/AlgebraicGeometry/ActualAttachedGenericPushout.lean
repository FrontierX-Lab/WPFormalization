import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutLiftMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRationalFamily

/-! Lifting a marked pushout to a family over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


variable {S : Scheme.{0}} {V : Type} [CommRing V] [Algebra V K]

/-- The canonical comparison with the pullback preserves every marked section. -/
theorem respects_marks (A : PointedPrestableFamily S 0 n) {p : X ⟶ k} {u : X ⟶ A.curve}
    {y : k ⟶ S} {a : Fin n → (k ⟶ X)} (h : IsPullback u p A.projection y)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hu : ∀ t, a t ≫ u = y ≫ A.marks t) (t : Fin n) :
    a t ≫ h.isoPullback.hom = fibreMarks A y t := by
  apply pullback.hom_ext
  · rw [Category.assoc, h.isoPullback_hom_fst, hu, fibreMarks_first]
  rw [Category.assoc, h.isoPullback_hom_snd, ha, fibreMarks_second]

/-- Transport both legs of a pushout along given isomorphisms of the sides. -/
theorem compare_pushouts {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    {X' Y' Z' : Scheme.{0}} {a' : S ⟶ X'} {b' : S ⟶ Y'} {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'}
    (h : IsPushout a b i j) (h' : IsPushout a' b' i' j')
    (e : X ≅ X') (f : Y ≅ Y') (he : a ≫ e.hom = a') (hf : b ≫ f.hom = b') :
    ∃ d : Z ≅ Z', i ≫ d.hom = e.hom ≫ i' ∧ j ≫ d.hom = f.hom ≫ j' := by
  have h₀ : IsPushout a b (e.hom ≫ i') (f.hom ≫ j') := by
    apply h'.of_iso (Iso.refl _) e.symm f.symm (Iso.refl _)
    · rw [← he, Category.assoc]
      simp
    · rw [← hf, Category.assoc]
      simp
    · simp
    simp
  exact ⟨IsPushout.isoIsPushout _ _ h h₀, IsPushout.inl_isoIsPushout_hom _ _ _ _,
    IsPushout.inr_isoIsPushout_hom _ _ _ _⟩

set_option maxHeartbeats 1100000 in
-- The two component models and their assembled model contribute three fibre comparisons.
/-- When the models can be attached along the final sections, the extension
property is preserved by an arbitrary marked pushout of generic fibres. -/
theorem Attached.glue (h : Attached V K) : Glue (Extends V K) := by
  intro m l X Y Z p q r a b i j _ _ hi hj hp ha hb
  obtain ⟨A,u,hu,ha,hua⟩ := ha
  obtain ⟨B,v,hv,hb,hvb⟩ := hb
  obtain ⟨D,d,f,hd,hf,hs,hg⟩ := h A B
  let y := Spec.algebraMap V K
  have h₁ := respects_marks A.prestable hu ha hua
  have h₂ := respects_marks B.prestable hv hb hvb
  obtain ⟨e,he,he'⟩ := compare_pushouts hp hg hu.isoPullback hv.isoPullback
    (h₁ (Fin.last m)) (h₂ (Fin.last l))
  have hbase : e.hom ≫ pullback.snd D.prestable.projection y = r := by
    apply hp.hom_ext
    · rw [← Category.assoc, he, Category.assoc, fibreMap_snd, hu.isoPullback_hom_snd, hi]
    rw [← Category.assoc, he', Category.assoc, fibreMap_snd, hv.isoPullback_hom_snd, hj]
  have hD : Extends V K (m + l) _ (pullback.snd D.prestable.projection y)
      (fibreMarks D.prestable y) :=
    ⟨D,_,IsPullback.of_hasPullback _ _,fibreMarks_second D.prestable y,
      fibreMarks_first D.prestable y⟩
  apply Extends.iso hD e hbase
  intro t
  rw [fibre_marks_add _ _ _ d f hd hf hs]
  cases t using Fin.addCases with
  | left t =>
    simp only [Fin.addCases_left, Category.assoc, he, ← Category.assoc (a _), h₁, y]
  | right t =>
    simp only [Fin.addCases_right, Category.assoc, he', ← Category.assoc (b _), h₂, y]

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
