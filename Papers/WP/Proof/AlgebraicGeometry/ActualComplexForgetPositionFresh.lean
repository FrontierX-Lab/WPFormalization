import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionCollision

/-! Motion through an ordinary section of a constant curve over any reduced affine base. -/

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

namespace Position

open Jet (D red)

variable {F : StableMarkedCurveFamily k g n}

theorem fresh_test {S : Scheme.{0}} [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    (hr : 2 < 2 * g + n) (p : k ⟶ F.prestable.curve)
    (q : S ⟶ k) (P : Fresh (cartesianStableFamily F q)) (x : k ⟶ S)
    (hx : x ≫ q = 𝟙 _) (hp : x ≫ P.a ≫ pullback.fst F.prestable.projection q = p)
    (y : D ⟶ S) (hy : red ≫ y = x) (he : y ≫ q = Jet.base)
    (hn : y ≫ P.a ≫ pullback.fst F.prestable.projection q ≠ Jet.base ≫ p) :
    Test hr F p := by
  let E := cartesianStableFamily F q
  let A : Family g (n + 1) := ⟨S,inferInstance,q,P.family⟩
  let _ : IsAffine A.base := inferInstanceAs (IsAffine S)
  let _ : IsReduced A.base := inferInstanceAs (IsReduced S)
  let L := drop hr A
  let _ : IsIso L.c := L.isIso fun _ K _ _ z _ => P.keep K z
  let u : L.old ⟶ E := {
    iso := (asIso L.c).symm
    hom_over := by
      change inv L.c ≫ A.family.prestable.projection = _
      rw [← L.over_base,IsIso.inv_hom_id_assoc]
    marks := by
      intro t
      change _ ≫ inv L.c = _
      rw [← L.marks,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
      rfl }
  have hu : mark hr A ≫ u.iso.hom = P.a := by
    change (P.a ≫ L.c) ≫ inv L.c = _
    rw [Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  let v := (cartesianStableFamilyFunctor x).map u
  let w := (stage F q x (𝟙 _) hx).hom
  let B : Lift hr F := ⟨A,inferInstance,inferInstance,x,hx,
    v ≫ w ≫ (cartesianStableFamilyIdentity.app F).hom⟩
  refine ⟨B,?_,y,hy,motion hr A u y he ?_⟩
  · have hv : v.iso.hom ≫ pullback.fst E.prestable.projection x =
        pullback.fst L.old.prestable.projection x ≫ u.iso.hom := pullback.lift_fst _ _ _
    change B.source.prestable.marks 0 ≫ fibreMap x L.c L.over_base ≫
      v.iso.hom ≫ w.iso.hom ≫ pullback.fst F.prestable.projection (𝟙 _) = _
    rw [show w.iso.hom ≫ _ = _ from stage_fst F q x _ hx,
      ← Category.assoc v.iso.hom,hv,Category.assoc,
      ← Category.assoc (fibreMap ..),fibreMap_fst,Category.assoc,
      ← Category.assoc (B.source.prestable.marks 0),
      show B.source.prestable.marks 0 ≫ _ = _ from
        cartesianMarks_fst _ x _ A.family.prestable.section_eq 0,Category.assoc]
    change x ≫ P.a ≫ L.c ≫ inv L.c ≫ pullback.fst F.prestable.projection q = _
    rw [IsIso.hom_inv_id_assoc,hp]
  dsimp only
  rw [← Category.assoc (mark hr A),hu,← Category.assoc red,hy,hp]
  exact hn

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
