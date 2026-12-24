import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointRegularValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedChartSpan

/-! The cotangent comparison attached to the actual common Cartesian curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)


def onCartesianFamilies :
    cartesianStableFamily G C.left ⟶ cartesianStableFamily F C.right := by
  let l := C.leftCart
  let r := C.rightCart
  refine ⟨l.isoPullback.symm ≪≫ r.isoPullback, ?_, ?_⟩
  · change (l.isoPullback.inv ≫ r.isoPullback.hom) ≫ pullback.snd _ _ = pullback.snd _ _
    rw [Category.assoc, r.isoPullback_hom_snd]
    apply (cancel_epi l.isoPullback.hom).mp
    rw [Iso.hom_inv_id_assoc, l.isoPullback_hom_snd]
  intro j
  have hl : C.marks j ≫ l.isoPullback.hom =
      (cartesianStableFamily G C.left).prestable.marks j := by
    apply pullback.hom_ext
    · rw [Category.assoc, l.isoPullback_hom_fst, C.leftMarks]
      exact (cartesianMarks_fst _ _ _ G.prestable.section_eq j).symm
    · rw [Category.assoc, l.isoPullback_hom_snd, C.section_eq]
      exact (cartesianMarks_snd _ _ _ G.prestable.section_eq j).symm
  rw [← hl, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  apply pullback.hom_ext
  · rw [Category.assoc, r.isoPullback_hom_fst, C.rightMarks]
    exact (cartesianMarks_fst _ _ _ F.prestable.section_eq j).symm
  · rw [Category.assoc, r.isoPullback_hom_snd, C.section_eq]
    exact (cartesianMarks_snd _ _ _ F.prestable.section_eq j).symm

end MarkedChartSpan

end WP.AlgebraicGeometry.MarkedCurves
