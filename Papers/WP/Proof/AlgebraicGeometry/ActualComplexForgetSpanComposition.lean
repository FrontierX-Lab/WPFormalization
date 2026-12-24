import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProjection

/-! Composition of comparisons over a common parameter scheme, with the actual curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

variable {A B D : Family g n} {W : Scheme.{0}}
    (L : MarkedChartSpan A.ground B.ground A.family B.family W)
    (R : MarkedChartSpan B.ground D.ground B.family D.family W)

/-- Composition keeps the original left-hand total space. -/
theorem compose (h : L.right = R.left) :
    ∃ (C : MarkedChartSpan A.ground D.ground A.family D.family W) (l : C.curve ⟶ L.curve)
      (r : C.curve ⟶ R.curve), C.left = L.left ∧ C.right = R.right ∧
      l ≫ L.projection = C.projection ∧ r ≫ R.projection = C.projection ∧
      l ≫ L.toLeft = C.toLeft ∧ r ≫ R.toRight = C.toRight ∧
      l ≫ L.toRight = r ≫ R.toLeft := by
  have hw : IsPullback R.toLeft R.projection B.family.prestable.projection L.right :=
    h.symm ▸ R.leftCart
  let v := L.rightCart.isoPullback ≪≫ hw.isoPullback.symm
  have hv : v.hom ≫ R.projection = L.projection := by
    simp only [v,Iso.trans_hom,Iso.symm_hom,Category.assoc,hw.isoPullback_inv_snd,
      L.rightCart.isoPullback_hom_snd]
  have he : v.hom ≫ R.toLeft = L.toRight := by
    simp only [v,Iso.trans_hom,Iso.symm_hom,Category.assoc,hw.isoPullback_inv_fst,
      L.rightCart.isoPullback_hom_fst]
  have hm (t : Fin n) : L.marks t ≫ v.hom = R.marks t := by
    apply R.leftCart.hom_ext
    · rw [Category.assoc,he,L.rightMarks,h,R.leftMarks]
    · rw [Category.assoc,hv,L.section_eq,R.section_eq]
  have hc : IsPullback v.hom L.projection R.projection (𝟙 W) :=
    IsPullback.of_horiz_isIso ⟨hv.trans (Category.comp_id _).symm⟩
  have hc' := hc.paste_horiz R.rightCart
  rw [Category.id_comp] at hc'
  have hb : L.left ≫ A.ground = R.right ≫ D.ground := by rw [L.comm,h,R.comm]
  refine ⟨⟨L.curve,L.projection,L.left,R.right,hb,L.toLeft,v.hom ≫ R.toRight,
    L.leftCart,hc',L.marks,L.section_eq,L.leftMarks,?_⟩,𝟙 _,v.hom,rfl,rfl,
    Category.id_comp _,hv,Category.id_comp _,rfl,(Category.id_comp _).trans he.symm⟩
  intro t
  rw [← Category.assoc,hm,R.rightMarks]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
