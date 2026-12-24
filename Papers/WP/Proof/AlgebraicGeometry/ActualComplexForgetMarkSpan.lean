import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkRefine
/-! Pull a family and a section through a marked span, retaining the marking squares. -/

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

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Vertical

variable {W S T : Scheme.{0}} {p : S ⟶ k} {q : T ⟶ k}
    {G : StableMarkedCurveFamily S g n} {H : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan p q G H W)
    {U V : Scheme.{0}} (l : V ⟶ U) (m : U ⟶ W) (f : V ⟶ H.prestable.curve)

theorem through (h : IsPullback f l H.prestable.projection (m ≫ L.right)) :
    ∃ r : V ⟶ L.curve, r ≫ L.toRight = f ∧ r ≫ L.projection = l ≫ m ∧
      IsPullback (r ≫ L.toLeft) l G.prestable.projection (m ≫ L.left) := by
  let r := L.rightCart.lift f (l ≫ m) (h.w.trans (Category.assoc _ _ _).symm)
  have hf : r ≫ L.toRight = f := L.rightCart.lift_fst _ _ _
  have hp : r ≫ L.projection = l ≫ m := L.rightCart.lift_snd _ _ _
  exact ⟨r, hf, hp, (IsPullback.of_right (hf.symm ▸ h) hp L.rightCart).paste_horiz L.leftCart⟩

theorem across {r : V ⟶ L.curve} (hr : r ≫ L.toRight = f)
    (hp : r ≫ L.projection = l ≫ m) {s : U ⟶ V} (hs : s ≫ l = 𝟙 _)
    {t : U ⟶ L.curve} (ht : t ≫ L.projection = m) (he : s ≫ f = t ≫ L.toRight) :
    s ≫ r = t := by
  apply L.rightCart.hom_ext
  · rw [Category.assoc, hr, he]
  rw [Category.assoc, hp, ← Category.assoc, hs, Category.id_comp, ht]

theorem across_mark {r : V ⟶ L.curve} (hr : r ≫ L.toRight = f)
    (hp : r ≫ L.projection = l ≫ m) {s : U ⟶ V} (hs : s ≫ l = 𝟙 _)
    (i : Fin n) (he : s ≫ f = (m ≫ L.right) ≫ H.prestable.marks i) :
    s ≫ r ≫ L.toLeft = (m ≫ L.left) ≫ G.prestable.marks i := by
  have h : s ≫ r = m ≫ L.marks i := by
    apply across L l m f hr hp hs
    · rw [Category.assoc, L.section_eq, Category.comp_id]
    rw [Category.assoc, L.rightMarks, ← Category.assoc, he]
  rw [← Category.assoc, h, Category.assoc, L.leftMarks, Category.assoc]

end Vertical
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
