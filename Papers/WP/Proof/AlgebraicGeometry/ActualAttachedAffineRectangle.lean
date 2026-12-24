import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedProductIdeal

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

private theorem kerRetraction (e : X ⟶ Z) (r : Z ⟶ X) (he : e ≫ r = 𝟙 X) :
    RingHom.ker (r ≫ e).appTop.hom = RingHom.ker e.appTop.hom := by
  ext x
  simp only [RingHom.mem_ker, Scheme.Hom.comp_appTop]
  change r.appTop (e.appTop x) = 0 ↔ e.appTop x = 0
  constructor
  · intro h
    have hx : r.appTop ≫ e.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop]
    exact (ConcreteCategory.congr_hom hx (e.appTop x)).symm.trans
      ((congrArg e.appTop h).trans (map_zero e.appTop.hom))
  · intro h
    rw [h]
    exact map_zero r.appTop.hom

private theorem appFix {r : Z ⟶ X} {s : Z ⟶ Z} (h : s ≫ r = r) (x : Γ(X, ⊤)) :
    s.appTop.hom (r.appTop x) = r.appTop x :=
  ConcreteCategory.congr_hom (show r.appTop ≫ s.appTop = r.appTop by
    rw [← Scheme.Hom.comp_appTop, h]) x

theorem meet (h : IsPullback f g p q) (ha : a ≫ p = 𝟙 S) (hb : b ≫ q = 𝟙 S)
    (hi : i ≫ f = 𝟙 X) (hi' : i ≫ g = p ≫ b)
    (hj : j ≫ g = 𝟙 Y) (hj' : j ≫ f = q ≫ a) : a ≫ i = b ≫ j := by
  apply h.hom_ext
  · rw [Category.assoc, hi, Category.comp_id, Category.assoc, hj', ← Category.assoc, hb,
      Category.id_comp]
  · rw [Category.assoc, hi', ← Category.assoc, ha, Category.id_comp, Category.assoc, hj,
      Category.comp_id]

theorem affine_rectangle [IsAffine X] [IsAffine Y] [IsAffine Z] [IsAffine S]
    [QuasiCompact i] [QuasiCompact j]
    (h : IsPullback f g p q) (ha : a ≫ p = 𝟙 S) (hb : b ≫ q = 𝟙 S)
    (hi : i ≫ f = 𝟙 X) (hi' : i ≫ g = p ≫ b)
    (hj : j ≫ g = 𝟙 Y) (hj' : j ≫ f = q ≫ a) :
    i.ker ⊓ j.ker = i.ker * j.ker := by
  have eq : (g ≫ j) ≫ (f ≫ i) = (f ≫ i) ≫ (g ≫ j) := by
    simp only [Category.assoc, reassoc_of% hj', reassoc_of% hi', meet h ha hb hi hi' hj hj',
      reassoc_of% h.w]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_inf, Pi.inf_apply, ideal_mul, Pi.mul_apply, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply]
  change RingHom.ker i.appTop.hom ⊓ RingHom.ker j.appTop.hom =
    RingHom.ker i.appTop.hom * RingHom.ker j.appTop.hom
  rw [← kerRetraction i f hi, ← kerRetraction j g hj]
  apply transverse (isPushout_appTop_of_isPullback h)
  · exact appFix (by simp only [Category.assoc, reassoc_of% hi])
  · exact appFix (by simp only [Category.assoc, reassoc_of% hj])
  · intro x
    exact ConcreteCategory.congr_hom (show (g ≫ j).appTop ≫ (f ≫ i).appTop =
        (f ≫ i).appTop ≫ (g ≫ j).appTop by
      rw [← Scheme.Hom.comp_appTop, ← eq, Scheme.Hom.comp_appTop]) x
  · exact appFix (by rw [Category.assoc, hi, Category.comp_id])
  · exact appFix (by rw [Category.assoc, hj, Category.comp_id])

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
