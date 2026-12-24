import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPreimmersionDetectsIso

/-! Descent of a Cartesian square from compatible contractions over local tests.
No common degree bound on the local section rings is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X Y S T : Scheme.{0}}

private theorem closedFactor (c : E ⟶ X) (g : X ⟶ Y)
    (hs : Function.Surjective c) (h : IsClosedMap (c ≫ g)) : IsClosedMap g := by
  intro U hU
  have e : (c ≫ g) '' (c ⁻¹' U) = g '' U := by
    change (g ∘ c) '' (c ⁻¹' U) = _
    rw [Set.image_comp, Set.image_preimage_eq U hs]
  rw [← e]
  exact h _ (hU.preimage c.continuous)

set_option maxHeartbeats 1700000 in
-- Keep the local contractions and the two underlying pullback squares together.
/-- A map from a quotient which is Cartesian after covering the target base by
flat preimmersions descends uniquely from compatible local contractions. -/
theorem actualCartesianDescentByLocalTests
    (c : E ⟶ X) [Epi c] (p : E ⟶ T) (q : X ⟶ T) (a : E ⟶ Y) (r : Y ⟶ S)
    (g : T ⟶ S) (hc : c ≫ q = p) (ha : a ≫ r = p ≫ g)
    (hs : Function.Surjective c) (hclosed : IsClosedMap (pullback.lift a p ha))
    (desc : (∀ x y : E, c x = c y → a x = a y) → ∃ f : X ⟶ Y, c ≫ f = a)
    (tests : ∀ t : T, ∃ (L : Scheme.{0}) (i : L ⟶ T), Flat i ∧ IsPreimmersion i ∧
      t ∈ Set.range i ∧ ∃ (B W : Scheme.{0}) (k : B ⟶ E) (p' : B ⟶ L)
        (j : W ⟶ X) (q' : W ⟶ L) (c' : B ⟶ W) (v : W ⟶ Y),
        IsPullback k p' p i ∧ IsPullback j q' q i ∧ IsPullback v q' r (i ≫ g) ∧
        Epi c' ∧ c' ≫ j = k ≫ c ∧ c' ≫ v = k ≫ a) :
    ∃! f : X ⟶ Y, IsPullback f q r g ∧ c ≫ f = a := by
  have fibre (x y : E) (e : c x = c y) : a x = a y := by
    obtain ⟨L, i, _, hi, ⟨t, ht⟩, B, W, k, p', j, q', c', v, P, Q, _, _, h₁, h₂⟩ :=
      tests (p x)
    have hy : p y = i t := by
      rw [ht, ← hc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
    obtain ⟨x', (hx' : k x' = x), _⟩ := Scheme.exists_preimage_of_isPullback P x t ht.symm
    obtain ⟨y', (hy' : k y' = y), _⟩ := Scheme.exists_preimage_of_isPullback P y t hy
    let _ : IsPreimmersion j := MorphismProperty.of_isPullback (P := @IsPreimmersion) Q.flip hi
    have ej : c' x' = c' y' := by
      apply j.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₁,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx', hy', e]
    rw [← hx', ← hy', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← h₂,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ej]
  obtain ⟨f, hf⟩ := desc fibre
  have hq : f ≫ r = q ≫ g := by
    apply (cancel_epi c).mp
    rw [← Category.assoc, hf, ha, ← Category.assoc, hc]
  let b := pullback.lift f q hq
  have bf : b ≫ pullback.fst r g = f := pullback.lift_fst _ _ _
  have bs : b ≫ pullback.snd r g = q := pullback.lift_snd _ _ _
  have hb : c ≫ b = pullback.lift a p ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, bf, hf, pullback.lift_fst]
    · rw [Category.assoc, bs, hc, pullback.lift_snd]
  have hi : IsIso b := by
    apply actualIsIso_of_flatPreimmersionTests b q (pullback.snd r g) bs
      (closedFactor c b hs (by rw [hb]; exact hclosed))
    intro t
    obtain ⟨L, i, fl, pre, ht, B, W, k, p', j, q', c', v, _, Q, V, he, h₁, h₂⟩ := tests t
    refine ⟨L, i, fl, pre, ht, W, j, q', Q, ?_⟩
    have e : j ≫ f = v := by
      apply (cancel_epi c').mp
      rw [← Category.assoc, h₁, Category.assoc, hf, h₂]
    have u : IsPullback ((j ≫ b) ≫ pullback.fst r g) q' r (i ≫ g) := by
      rw [Category.assoc, bf, e]
      exact V
    exact u.of_right (by rw [Category.assoc, bs, Q.w]) (IsPullback.of_hasPullback r g)
  exact ⟨f, ⟨IsPullback.of_iso_pullback ⟨hq⟩ (asIso b) bf bs, hf⟩,
    fun w hw => (cancel_epi c).mp (hw.2.trans hf.symm)⟩

end WP.AlgebraicGeometry.MarkedCurves
