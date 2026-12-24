import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedIdealChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedAffineRectangle

/-! The product ideal of two transverse sections in a fibre product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

theorem intersection (h : IsPullback f g p q) (ha : a ≫ p = 𝟙 S) (hb : b ≫ q = 𝟙 S)
    (hi : i ≫ f = 𝟙 X) (hi' : i ≫ g = p ≫ b)
    (hj : j ≫ g = 𝟙 Y) (hj' : j ≫ f = q ≫ a) :
    IsPullback a b i j := by
  refine IsPullback.mk' (meet h ha hb hi hi' hj hj') ?_ ?_
  · intro T x y he _
    have e := congrArg (· ≫ p) he
    simpa only [Category.assoc, ha, Category.comp_id] using e
  · intro T x y e
    have hx : x = y ≫ q ≫ a := by
      simpa only [Category.assoc, hi, hj', Category.comp_id] using congrArg (· ≫ f) e
    have hy : x ≫ p ≫ b = y := by
      simpa only [Category.assoc, hi', hj, Category.comp_id] using congrArg (· ≫ g) e
    refine ⟨x ≫ p, ?_, (Category.assoc _ _ _).trans hy⟩
    simp only [hx, Category.assoc, reassoc_of% ha]

theorem ker_pull {l : T ⟶ W} {v : T ⟶ X} {w : W ⟶ Z}
    [IsClosedImmersion i] (H : IsPullback l v w i) :
    i.ker.comap w = l.ker := by
  rw [← ker_fst_of_isClosedImmersion, ← Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom,
    H.isoPullback_hom_fst]

theorem open_pull {l : T ⟶ W} {v : T ⟶ X} {w : W ⟶ Z} {s : W ⟶ T}
    [Mono v] [Mono w] (hi : i ≫ f = 𝟙 X) (hf : s ≫ v = w ≫ f) (e : l ≫ w = v ≫ i) :
    IsPullback l v w i := by
  refine IsPullback.mk' e (fun _ _ _ _ h => (cancel_mono v).mp h) ?_
  intro A x y h
  have hy : (x ≫ s) ≫ v = y := by
    rw [Category.assoc, hf, ← Category.assoc, h, Category.assoc, hi, Category.comp_id]
  refine ⟨x ≫ s, (cancel_mono w).mp ?_, hy⟩
  rw [Category.assoc, e, ← Category.assoc, hy, h]

theorem rectangle {U V : Scheme.{0}} [IsAffine U] [IsAffine V] [IsAffine S]
    (u : U ⟶ X) (v : V ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v]
    (a' : S ⟶ U) (b' : S ⟶ V) (ea : a' ≫ u = a) (eb : b' ≫ v = b)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsAffine W]
    (h : IsPullback f g p q) (ha : a ≫ p = 𝟙 S) (hb : b ≫ q = 𝟙 S)
    (hi : i ≫ f = 𝟙 X) (hi' : i ≫ g = p ≫ b)
    (hj : j ≫ g = 𝟙 Y) (hj' : j ≫ f = q ≫ a)
    {s : W ⟶ U} {t : W ⟶ V} (H : IsPullback s t (u ≫ p) (v ≫ q))
    (w : W ⟶ Z) [IsOpenImmersion w] (hf : s ≫ u = w ≫ f) (hg : t ≫ v = w ≫ g) :
    (i.ker ⊓ j.ker).comap w = (i.ker * j.ker).comap w := by
  have ha' : a' ≫ u ≫ p = 𝟙 _ := by rw [← Category.assoc, ea, ha]
  have hb' : b' ≫ v ≫ q = 𝟙 _ := by rw [← Category.assoc, eb, hb]
  let l := H.lift (𝟙 U) ((u ≫ p) ≫ b') (by
    rw [Category.assoc, hb', Category.comp_id, Category.id_comp])
  let r := H.lift ((v ≫ q) ≫ a') (𝟙 V) (by
    rw [Category.assoc, ha', Category.comp_id, Category.id_comp])
  have el : l ≫ w = u ≫ i := by
    apply h.hom_ext
    · rw [Category.assoc, ← hf, ← Category.assoc, H.lift_fst, Category.id_comp, Category.assoc,
        hi, Category.comp_id]
    · rw [Category.assoc, ← hg, ← Category.assoc, H.lift_snd, Category.assoc, eb, Category.assoc,
        Category.assoc, hi']
  have er : r ≫ w = v ≫ j := by
    apply h.hom_ext
    · rw [Category.assoc, ← hf, ← Category.assoc, H.lift_fst, Category.assoc, ea, Category.assoc,
        Category.assoc, hj']
    · rw [Category.assoc, ← hg, ← Category.assoc, H.lift_snd, Category.id_comp, Category.assoc,
        hj, Category.comp_id]
  have _ : QuasiCompact l := inferInstance
  have _ : QuasiCompact r := inferInstance
  rw [open_inf, open_mul, ker_pull (open_pull hi hf el), ker_pull (open_pull hj hg er)]
  exact affine_rectangle H ha' hb' (H.lift_fst _ _ _) (H.lift_snd _ _ _)
    (H.lift_snd _ _ _) (H.lift_fst _ _ _)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
