import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTraitComparison

/-! Lift a point away from the old sections to a marked curve with specified contraction. -/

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

theorem Fresh.lift (hr : 2 < 2 * g + n) {F : StableMarkedCurveFamily k g n}
    (P : Fresh F) : ∃ B : Lift hr F, B.point = P.a := by
  let A : Family g (n + 1) := ⟨k,inferInstance,𝟙 _,P.family⟩
  let _ : IsAffine A.base := inferInstanceAs (IsAffine k)
  let _ : IsReduced A.base := inferInstanceAs (IsReduced k)
  let D := drop hr A
  let _ : IsIso D.c := D.isIso fun _ K _ _ y _ => P.keep K y
  let u : D.old ⟶ F := {
    iso := (asIso D.c).symm
    hom_over := by
      change inv D.c ≫ A.family.prestable.projection = _
      rw [← D.over_base,IsIso.inv_hom_id_assoc]
    marks := by
      intro t
      change _ ≫ inv D.c = _
      rw [← D.marks,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
      rfl }
  let i : cartesianStableFamily D.old (𝟙 k) ⟶ F :=
    (cartesianStableFamilyIdentity.app D.old).hom ≫ u
  let B : Lift hr F := ⟨A, inferInstance, inferInstance, 𝟙 k, Category.id_comp _, i⟩
  refine ⟨B,?_⟩
  change B.source.prestable.marks 0 ≫ fibreMap (𝟙 k) D.c D.over_base ≫
    pullback.fst D.old.prestable.projection (𝟙 k) ≫ inv D.c = _
  rw [← Category.assoc (fibreMap ..),fibreMap_fst,Category.assoc,IsIso.hom_inv_id,
    Category.comp_id]
  exact (cartesianMarks_fst _ (𝟙 k) _ A.family.prestable.section_eq 0).trans
    (Category.id_comp _)


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
