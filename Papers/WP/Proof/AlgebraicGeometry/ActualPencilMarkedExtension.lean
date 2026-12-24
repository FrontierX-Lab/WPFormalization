import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStableMaps

/-! Restore the ordered markings and the stable open in a lift, keeping
both the original family and its specified comparison after reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PrestableLog PencilLift StableMarkedFamilyOver

variable {g n : ℕ} (hr : 2 < 2 * g + n) (m : ℕ)


variable {T Z : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of ℂ)}
    {G : StableMarkedCurveFamily T g n}
    (B : MarkedChartSpan q (models hr m).ground G (models hr m).family Z)
    {t : T ⟶ Spec (CommRingCat.of (param m g))}
    {v : G.prestable.curve ⟶ curve (universalParameter m g)}

theorem ordered_lift (h : Surjective B.left)
    (hb : B.left ≫ t = B.right ≫ baseTable hr m)
    (hv : B.toLeft ≫ v = B.toRight ≫ curveTable hr m)
    (H : IsPullback v G.prestable.projection (family m g) t) :
    ∃ a : T ⟶ (models hr m).base, a ≫ baseTable hr m = t ∧ B.left ≫ a = B.right ∧
      ∀ j, a ≫ inclusion hr m ≫ (ordered m g n).point j = G.prestable.marks j ≫ v := by
  have hs (j) : (G.prestable.marks j ≫ v) ≫ family m g = t := by
    rw [Category.assoc, H.w, ← Category.assoc, G.prestable.section_eq, Category.id_comp]
  obtain ⟨b, ⟨ht,hm⟩, -⟩ := (ordered m g n).factors t (fun j => G.prestable.marks j ≫ v) hs
  have hred : B.left ≫ b = B.right ≫ inclusion hr m := by
    apply ((ordered m g n).factors (B.left ≫ t) (fun j => B.left ≫ G.prestable.marks j ≫ v)
      (fun j => by rw [Category.assoc B.left, hs])).unique
    · exact ⟨by rw [Category.assoc, ht], fun j => by rw [Category.assoc, hm]⟩
    · refine ⟨by rw [Category.assoc, hb], fun j => ?_⟩
      rw [Category.assoc, ← Category.assoc B.left, ← B.leftMarks, Category.assoc, hv,
        ← Category.assoc (B.marks j), B.rightMarks, Category.assoc, table_marks]
  have hrange : Set.range b ⊆ Set.range (inclusion hr m) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := B.left.surjective x
    exact ⟨B.right y, congrArg (fun f => f y) hred.symm⟩
  let a := IsOpenImmersion.lift (inclusion hr m) b hrange
  have ha : a ≫ inclusion hr m = b := IsOpenImmersion.lift_fac _ _ _
  refine ⟨a, ?_, ?_, fun j => ?_⟩
  · rw [baseTable, ← Category.assoc, ha, ht]
  · rw [← cancel_mono (inclusion hr m), Category.assoc, ha, hred]
  · rw [← Category.assoc, ha, hm]

set_option maxHeartbeats 800000 in
-- Compare both the total map and the base map using the table pullback.
theorem marked_lift (h : Surjective B.left)
    (ht : t ≫ Spec.algebraMap ℂ (param m g) = q)
    (hb : B.left ≫ t = B.right ≫ baseTable hr m)
    (hv : B.toLeft ≫ v = B.toRight ≫ curveTable hr m)
    (H : IsPullback v G.prestable.projection (family m g) t) :
    ∃ L : MarkedChartSpan q (models hr m).ground G (models hr m).family T,
      L.left = 𝟙 T ∧ B.Factors L B.left := by
  obtain ⟨a, ha, hred, hm⟩ := ordered_lift hr m B h hb hv H
  let p := G.prestable.projection
  let s := (models hr m).family.prestable.projection
  let J := table_square hr m
  let w := J.lift v (p ≫ a) (by rw [Category.assoc, ha]; exact H.w)
  have hw : w ≫ curveTable hr m = v := J.lift_fst _ _ _
  have hw' : w ≫ s = p ≫ a := J.lift_snd _ _ _
  have hc : IsPullback w p s a := by
    apply IsPullback.of_right _ hw' J
    rw [hw, ha]
    exact H
  have hg : 𝟙 T ≫ q = a ≫ (models hr m).ground := by
    rw [Category.id_comp, table_ground, ← Category.assoc, ha, ht]
  have hx (j) : G.prestable.marks j ≫ w = a ≫ (models hr m).family.prestable.marks j := by
    apply J.hom_ext
    · rw [Category.assoc, hw, Category.assoc, table_marks, hm]
    · change (_ ≫ w) ≫ s = (_ ≫ _) ≫ s
      rw [Category.assoc, hw', Category.assoc, ← Category.assoc (G.prestable.marks j),
        show G.prestable.marks j ≫ p = 𝟙 T from G.prestable.section_eq j,
        show (models hr m).family.prestable.marks j ≫ s = 𝟙 _ from
          (models hr m).family.prestable.section_eq j,
        Category.id_comp, Category.comp_id]
  refine ⟨⟨_, p, 𝟙 _, a, hg, 𝟙 _, w, IsPullback.of_horiz_isIso ⟨by simp [p]⟩,
      hc, G.prestable.marks, G.prestable.section_eq, fun i => by simp, hx⟩, rfl,
    Category.comp_id _, hred, B.toLeft, B.leftCart.w, Category.comp_id _, ?_⟩
  change B.toLeft ≫ w = B.toRight
  apply J.hom_ext
  · rw [Category.assoc, hw, hv]
  · change (_ ≫ w) ≫ s = B.toRight ≫ s
    rw [Category.assoc, hw', ← Category.assoc, show B.toLeft ≫ p = _ from B.leftCart.w,
      Category.assoc, hred]
    exact B.rightCart.w.symm

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
