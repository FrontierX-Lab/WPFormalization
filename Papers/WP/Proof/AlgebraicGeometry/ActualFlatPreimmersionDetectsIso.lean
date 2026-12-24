import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! Detecting isomorphisms on closed maps by testing over flat preimmersions.
In particular this applies to all local rings of an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}}

/-- Flatness makes the surjections on stalks of a preimmersion injective. -/
theorem actualFlatPreimmersion_stalkIso (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, f.stalkMap_surjective x⟩
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

private theorem liftPoint {T W : Scheme.{0}} {q : X ⟶ S} {i : T ⟶ S}
    {j : W ⟶ X} {b : W ⟶ T} (H : IsPullback j b q i)
    (x : X) (w : q x ∈ Set.range i) : ∃ a : W, j a = x := by
  obtain ⟨t, ht⟩ := w
  obtain ⟨a, ha, _⟩ := Scheme.exists_preimage_of_isPullback H x t ht.symm
  exact ⟨a, ha⟩

/-- The test schemes need only meet every point. The two displayed squares
identify the *same* scheme with both pulled spaces, via the given morphism. -/
theorem actualIsIso_of_flatPreimmersionTests (f : X ⟶ Y) (q : X ⟶ S) (p : Y ⟶ S)
    (hf : f ≫ p = q) (hc : IsClosedMap f)
    (localTest : ∀ s : S, ∃ (T : Scheme.{0}) (i : T ⟶ S), Flat i ∧ IsPreimmersion i ∧
      s ∈ Set.range i ∧ ∃ (W : Scheme.{0}) (j : W ⟶ X) (b : W ⟶ T),
        IsPullback j b q i ∧ IsPullback (j ≫ f) b p i) : IsIso f := by
  rw [isIso_iff_isIso_stalkMap]
  constructor
  · apply TopCat.isIso_of_bijective_of_isClosedMap _ _ hc
    constructor
    · intro x y e
      obtain ⟨T, i, _, hi, hs, W, j, b, H, J⟩ := localTest (q x)
      have he : q y = q x := by
        rw [← hf, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
      obtain ⟨u, rfl⟩ := liftPoint H x hs
      obtain ⟨v, rfl⟩ := liftPoint H y (he.symm ▸ hs)
      let _ : IsPreimmersion (j ≫ f) := MorphismProperty.of_isPullback J.flip hi
      exact congrArg j ((j ≫ f).isEmbedding.injective e)
    · intro y
      obtain ⟨T, i, _, _, hs, W, j, b, _, J⟩ := localTest (p y)
      obtain ⟨u, hu⟩ := liftPoint J y hs
      exact ⟨j u, hu⟩
  · intro x
    obtain ⟨T, i, hflat, hi, hs, W, j, b, H, J⟩ := localTest (q x)
    obtain ⟨u, rfl⟩ := liftPoint H x hs
    let _ : IsPreimmersion j := MorphismProperty.of_isPullback H.flip hi
    let _ : IsPreimmersion (j ≫ f) := MorphismProperty.of_isPullback J.flip hi
    let _ : Flat j := MorphismProperty.of_isPullback H.flip hflat
    let _ : Flat (j ≫ f) := MorphismProperty.of_isPullback J.flip hflat
    let _ : IsIso (j.stalkMap u) := actualFlatPreimmersion_stalkIso j u
    have h := actualFlatPreimmersion_stalkIso (j ≫ f) u
    rw [Scheme.Hom.stalkMap_comp] at h
    exact IsIso.of_isIso_comp_right _ (j.stalkMap u)

end WP.AlgebraicGeometry.MarkedCurves
