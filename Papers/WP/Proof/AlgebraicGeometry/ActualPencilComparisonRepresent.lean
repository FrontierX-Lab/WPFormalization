import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonOrder

/-! Represent a table pullback with prescribed ordered sections in the actual comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation

local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {P Y S : Scheme.{0}} {F : StableMarkedCurveFamily K g n}
    (C : MarkedChartSpan (𝟙 K) (models hr m).ground F (models hr m).family P)
    {j : Y ⟶ F.prestable.curve} {p : Y ⟶ S} {r : S ⟶ K}
    (H : IsPullback j p F.prestable.projection r)

local notation "M" => models hr m
local notation "D" => ordered m g n
local notation "E" => universalParameter m g
variable {a : S ⟶ Spec (CommRingCat.of (param m g))} {v : Y ⟶ curve (universalParameter m g)}
    (hv : IsPullback v p (PencilGrad.family m g) a)


include H hv in
theorem represent (hc : C.Universal) (ha : a ≫ Spec.algebraMap ℂ (param m g) = r)
    (u : S ⟶ (M).base) (hu : u ≫ baseTable hr m = a)
    (hm : ∀ k, u ≫ inclusion hr m ≫ (D).point k = mark H k ≫ v) :
    ∃ x : Points C r, x.val ≫ C.right = u ∧ total C H x = v := by
  let s := (M).family.prestable.projection
  let J := table_square hr m
  let w := J.lift v (p ≫ u) (by rw [Category.assoc, hu]; exact hv.w)
  have hw : w ≫ curveTable hr m = v := J.lift_fst _ _ _
  have hw' : w ≫ s = p ≫ u := J.lift_snd _ _ _
  have hsq : IsPullback w p s u := by
    apply IsPullback.of_right _ hw' J
    rw [hw, hu]
    exact hv
  have hmark (k) : mark H k ≫ w = u ≫ (M).family.prestable.marks k := by
    apply J.hom_ext
    · rw [Category.assoc, hw, Category.assoc, table_marks, hm]
    · change (_ ≫ w) ≫ s = (_ ≫ _) ≫ s
      rw [Category.assoc, hw', mark_down_assoc, Category.assoc,
        show (M).family.prestable.marks k ≫ s = 𝟙 _ from (M).family.prestable.section_eq k,
        Category.comp_id]
  have hgr : r ≫ 𝟙 K = u ≫ (M).ground := by
    rw [Category.comp_id, table_ground, ← Category.assoc, hu, ha]
  let B : MarkedChartSpan (𝟙 K) (M).ground F (M).family S :=
    ⟨Y, p, r, u, hgr, j, w, H, hsq, mark H, mark_down H, mark_left H, hmark⟩
  obtain ⟨x, ⟨hl, hR, z, hz, h₁, h₂⟩, _⟩ := hc B
  let y : Points C r := ⟨x, hl⟩
  have he : lift C H y = z :=
    C.leftCart.hom_ext ((lift_left C H y).trans h₁.symm) ((lift_down C H y).trans hz.symm)
  refine ⟨y, hR, ?_⟩
  rw [total, he, ← Category.assoc, h₂]
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
