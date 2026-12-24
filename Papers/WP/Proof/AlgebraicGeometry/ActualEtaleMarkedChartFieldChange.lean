import Papers.WP.Proof.AlgebraicGeometry.ActualContractionBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The genuine chart of the original curve remains étale over a lifted field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual original chart, pulled along a chosen lift of the field-valued
coefficient, maps étale to the same original field fibre. -/
theorem actualEtale_originalChart_fieldChange {A X B Y : Scheme.{0}}
    (a : A ⟶ X) [Etale a] (f : X ⟶ Y) (r : A ⟶ B) (v : B ⟶ Y) [Etale v]
    (hGround : a ≫ f = r ≫ v)
    {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y)
    (b : Spec (CommRingCat.of K) ⟶ B) (hb : b ≫ v = t) :
    ∃ u : pullback r b ⟶ pullback f t, Etale u ∧
      u ≫ pullback.fst f t = pullback.fst r b ≫ a ∧
      u ≫ pullback.snd f t = pullback.snd r b := by
  let S := Spec (CommRingCat.of K)
  let W := pullback v t
  let q := pullback.fst v t
  let p := pullback.snd v t
  let Q := pullback r q
  let l := pullback.fst r q
  let k := pullback.snd r q
  let i : S ⟶ W := pullback.lift b (𝟙 _) (by rw [hb, Category.id_comp])
  have hi₀ : i ≫ q = b := pullback.lift_fst _ _ _
  have hi₁ : i ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  let : Etale p := inferInstance
  let : Etale (i ≫ p) := hi₁.symm ▸ inferInstanceAs (Etale (𝟙 S))
  let : Etale i := Etale.of_comp i p
  have hQ : IsPullback l (k ≫ p) (a ≫ f) t := by
    rw [hGround]
    exact ((IsPullback.of_hasPullback r q).flip.paste_horiz (IsPullback.of_hasPullback v t).flip).flip
  let J := hQ.isoPullback
  have hB : IsPullback (pullback.fst r b) (pullback.snd r b) r (i ≫ q) :=
    hi₀.symm ▸ IsPullback.of_hasPullback r b
  let d := (IsPullback.of_hasPullback r q).lift (pullback.fst r b) (pullback.snd r b ≫ i)
    (hB.w.trans (Category.assoc _ _ _).symm)
  have hd₁ : d ≫ l = pullback.fst r b := (IsPullback.of_hasPullback r q).lift_fst _ _ _
  have hd₂ : d ≫ k = pullback.snd r b ≫ i := (IsPullback.of_hasPullback r q).lift_snd _ _ _
  have hdCart : IsPullback d (pullback.snd r b) k i := hB.of_right' (IsPullback.of_hasPullback r q)
  let : Etale d := MorphismProperty.of_isPullback (P := @Etale) hdCart.flip inferInstance
  let j := actualContractionBaseChange a f t
  let : Etale j := MorphismProperty.of_isPullback (P := @Etale) (actualContractionBaseChange_isPullback a f t) inferInstance
  refine ⟨d ≫ J.hom ≫ j, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, actualContractionBaseChange_fst, ← Category.assoc J.hom,
      hQ.isoPullback_hom_fst, ← Category.assoc, hd₁]
  · rw [Category.assoc, Category.assoc, actualContractionBaseChange_snd, hQ.isoPullback_hom_snd,
      ← Category.assoc d, hd₂, Category.assoc, hi₁, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
