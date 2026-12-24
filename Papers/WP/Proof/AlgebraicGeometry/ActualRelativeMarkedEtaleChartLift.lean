import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original arbitrary section lifts to a common relative étale chart after an actual étale base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The common relative étale chart through the original section becomes a genuinely marked
common chart over an étale base. The lift preserves the actual points and marking maps. -/
theorem actualRelativeMarkedEtaleChart_exists
    {S X C W Y : Scheme} (f : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)
    (j : C ⟶ S) [Etale j] (p : W ⟶ C)
    (left : Y ⟶ X) [Etale left] (right : Y ⟶ W) [Etale right]
    (hGround : left ≫ f = right ≫ p ≫ j) (s : S) (y : Y) (hy : left y = σ s) :
    ∃ (B : CommRingCat) (v : Spec B ⟶ S) (w : Spec B ⟶ C) (t : Spec B),
      Etale v ∧ Etale w ∧ w ≫ j = v ∧ v t = s ∧
      ∃ (Z : Scheme) (l : Z ⟶ pullback f v) (r : Z ⟶ pullback p w) (τ : Spec B ⟶ Z),
        Etale l ∧ Etale r ∧ l ≫ pullback.snd f v = r ≫ pullback.snd p w ∧
        (τ ≫ l) ≫ pullback.snd f v = 𝟙 (Spec B) ∧
        (τ ≫ l) ≫ pullback.fst f v = v ≫ σ ∧
        ((τ ≫ r) ≫ pullback.fst p w) t = right y := by
  obtain ⟨t₀, ht₀Y, ht₀S⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := left) (g := σ) y s hy
  obtain ⟨B, u, hu, t, ht⟩ := Scheme.exists_Spec_apply_eq t₀
  let T := Spec B
  let : IsOpenImmersion u := hu
  let q := u ≫ pullback.fst left σ
  let v := u ≫ pullback.snd left σ
  let w := q ≫ right ≫ p
  let : Etale v := inferInstanceAs (Etale (u ≫ pullback.snd left σ))
  have hq : q ≫ left = v ≫ σ := by
    unfold q v
    simp only [Category.assoc, pullback.condition]
  have hty : q t = y := by
    change (pullback.fst left σ) (u t) = y
    rw [ht]
    exact ht₀Y
  have hts : v t = s := by
    change (pullback.snd left σ) (u t) = s
    rw [ht]
    exact ht₀S
  have hvw : w ≫ j = v := by
    change (q ≫ right ≫ p) ≫ j = v
    simp only [Category.assoc]
    rw [← hGround, ← Category.assoc, hq,
      Category.assoc, hσ, Category.comp_id]
  let : Etale (w ≫ j) := hvw.symm ▸ (inferInstance : Etale v)
  let : Etale w := Etale.of_comp w j
  let Z := pullback (right ≫ p) w
  let a := pullback.fst (right ≫ p) w
  let b := pullback.snd (right ≫ p) w
  let : Etale a := inferInstanceAs (Etale (pullback.fst (right ≫ p) w))
  have hab : a ≫ right ≫ p = b ≫ w := pullback.condition
  have hL : (a ≫ left) ≫ f = b ≫ v := by
    rw [Category.assoc, hGround, ← Category.assoc a, ← Category.assoc _ p j,
      show ((a ≫ right) ≫ p) = b ≫ w from (Category.assoc _ _ _).trans hab,
      Category.assoc, hvw]
  let l := pullback.lift (a ≫ left) b hL
  let r := pullback.lift (a ≫ right) b ((Category.assoc _ _ _).trans hab)
  have hLf : l ≫ pullback.fst f v = a ≫ left := pullback.lift_fst _ _ _
  have hLs : l ≫ pullback.snd f v = b := pullback.lift_snd _ _ _
  have hRf : r ≫ pullback.fst p w = a ≫ right := pullback.lift_fst _ _ _
  have hRs : r ≫ pullback.snd p w = b := pullback.lift_snd _ _ _
  let : Etale (l ≫ pullback.fst f v) := hLf.symm ▸ (inferInstance : Etale (a ≫ left))
  let : Etale (r ≫ pullback.fst p w) := hRf.symm ▸ (inferInstance : Etale (a ≫ right))
  let : Etale l := Etale.of_comp l (pullback.fst f v)
  let : Etale r := Etale.of_comp r (pullback.fst p w)
  let τ := pullback.lift q (𝟙 T) (by change w = (𝟙 T) ≫ w; rw [Category.id_comp])
  have hτa : τ ≫ a = q := pullback.lift_fst _ _ _
  have hτb : τ ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  refine ⟨B, v, w, t, inferInstance, inferInstance, hvw, hts, Z, l, r, τ,
    inferInstance, inferInstance, hLs.trans hRs.symm, ?_, ?_, ?_⟩
  · rw [Category.assoc, hLs]
    exact hτb
  · rw [Category.assoc, hLf, ← Category.assoc, hτa]
    exact hq
  · rw [Category.assoc, hRf, ← Category.assoc, hτa, Scheme.Hom.comp_apply, hty]

end WP.AlgebraicGeometry
