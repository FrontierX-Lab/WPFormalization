import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreLift

/-! The ordered collision trinion over the fixed old curve, with both contraction restrictions. -/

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

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

set_option maxHeartbeats 1500000 in
-- Keep the actual three points and the contraction square when transporting the old curve.
theorem collision (t : Fin n) (ht : B.point = F.prestable.marks t) :
    ∃ I : Split F t Tail.model B.source, I.i ≫ B.contract = 𝟙 _ ∧
      I.j ≫ B.contract = Tail.model.prestable.projection ≫ F.prestable.marks t := by
  have hx := (B.point_eq_iff t).mp ht
  obtain ⟨i,j,u,v,b,hi,hi',hj,H,J,hc,hp,hu,hv,hb,hu',hv',huv,hub,hvb⟩ :=
    collision_attachment B.A hr t B.x hx
  change i ≫ B.c = 𝟙 _ at hi
  have hjc : j ≫ B.c = WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ ≫
      B.target.prestable.marks t := H.w
  obtain ⟨e,he,he₀,he₁,he₂⟩ := ordered_points (𝟙 k) u v b hu hv hb huv hub hvb
  have hbase : B.c ≫ B.target.prestable.projection = B.source.prestable.projection :=
    fibreMap_snd B.x _ _
  let D := drop hr B.A
  have hm : IsPullback (B.target.prestable.marks t) (Tail.model.prestable.marks 2) i
      (e.hom ≫ j) := by
    have h : IsPullback (𝟙 k) (Tail.model.prestable.marks 2) b e.hom :=
      IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans he₂.symm⟩
    have H' := h.paste_horiz J
    rw [Category.id_comp] at H'
    exact H'
  have hr' : Set.range (e.hom ≫ j) = Set.range j := by
    change Set.range (j ∘ e.hom) = _
    rw [Set.range_comp, e.hom.surjective.range_eq, Set.image_univ]
  let I : Split B.target t Tail.model B.source := {
    i, j := e.hom ≫ j
    hi := by
      rw [← hbase, ← Category.assoc, hi]
      exact Category.id_comp B.target.prestable.projection
    hj := by rw [Category.assoc,hp,he]
    first := hi'
    second := inferInstance
    meet := hm
    cover := by rw [hr']; exact hc
    fresh := by rw [← Category.assoc,he₀]; exact hu'.symm
    here := by rw [← Category.assoc,he₁]; exact hv'.symm
    away := residual_marks D (system_away g n g n hr B.A) t B.x hx i hi }
  refine ⟨I.transfer B.toOld.symm (𝟙 _) (𝟙 _), ?_, ?_⟩
  · change (B.toOld.iso.inv ≫ i ≫ 𝟙 _) ≫ B.c ≫ B.toOld.iso.hom = _
    rw [Category.comp_id, Category.assoc, ← Category.assoc i, hi, Category.id_comp,
      Iso.inv_hom_id]
  change (𝟙 _ ≫ (e.hom ≫ j) ≫ 𝟙 _) ≫ B.c ≫ B.toOld.iso.hom = _
  rw [Category.comp_id, Category.id_comp, Category.assoc, ← Category.assoc j, hjc,
    Category.assoc, B.toOld.marks, ← Category.assoc, he]

theorem unique_section (t : Fin n) (ht : B.point = F.prestable.marks t)
    (i i' : F.prestable.curve ⟶ B.source.prestable.curve)
    (hi : i ≫ B.contract = 𝟙 _) (hi' : i' ≫ B.contract = 𝟙 _) : i' = i := by
  apply (cancel_epi B.toOld.iso.hom).mp
  apply collision_section_unique B.A hr t B.x ((B.point_eq_iff t).mp ht)
  · apply (cancel_mono B.toOld.iso.hom).mp
    change ((B.toOld.iso.hom ≫ i) ≫ B.c) ≫ B.toOld.iso.hom = _
    rw [Category.assoc, Category.assoc, ← contract, hi,
      Category.comp_id, Category.id_comp]
  apply (cancel_mono B.toOld.iso.hom).mp
  change ((B.toOld.iso.hom ≫ i') ≫ B.c) ≫ B.toOld.iso.hom = _
  rw [Category.assoc, Category.assoc, ← contract, hi',
    Category.comp_id, Category.id_comp]

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
