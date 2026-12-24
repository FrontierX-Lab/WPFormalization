import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResiduePresentation

/-! The cartesian square of Hom transports identifies the scalar residue maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Sections

variable {X Y S T : Scheme.{0}} (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ S) (e : τ ≫ f = t ≫ σ)
    {M N : X.Modules} {M' N' : Y.Modules} {W : S.Modules} {W' : T.Modules}
    (a : (Scheme.Modules.pullback f).obj M ≅ M')
    (b : (Scheme.Modules.pullback f).obj N ≅ N')
    (u : (Scheme.Modules.pullback σ).obj M ≅ W)
    (v : (Scheme.Modules.pullback τ).obj M' ≅ W')
    (d : W ≅ (Scheme.Modules.pullback σ).obj N)
    (k : W' ≅ (Scheme.Modules.pullback τ).obj N')
    (p : (Scheme.Modules.pullback t).obj W ⟶ W')
    (ha : (Scheme.Modules.pullback t).map u.hom ≫ p = induced σ τ f t e a.hom ≫ v.hom)
    (hb : p ≫ k.hom = (Scheme.Modules.pullback t).map d.hom ≫ induced σ τ f t e b.hom)

include ha hb in
theorem residue_square
    (i : homSheaf S W W ≅ unit S) (j : homSheaf T W' W' ≅ unit T)
    (hi : i.inv = actualRankOneScalarEnd W) (hj : j.inv = actualRankOneScalarEnd W') :
    induced σ τ f t e (transport f a b) ≫ transport τ v k.symm ≫ j.hom =
      (Scheme.Modules.pullback t).map (transport σ u d.symm ≫ i.hom) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso t).hom := by
  let P := inverseImagePathIso f τ σ t e.symm
  let q := (Scheme.Modules.pullback t).mapIso d ≪≫ P.app N ≪≫
    (Scheme.Modules.pullback τ).mapIso b ≪≫ k.symm
  have hq : q.hom = p := by
    apply (cancel_mono k.hom).mp
    change ((Scheme.Modules.pullback t).map d.hom ≫ P.hom.app N ≫
      (Scheme.Modules.pullback τ).map b.hom ≫ k.inv) ≫ k.hom = _
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hb, ← path]
  have hm : P.app M ≪≫ (Scheme.Modules.pullback τ).mapIso a ≪≫ v =
      (Scheme.Modules.pullback t).mapIso u ≪≫ q := by
    apply Iso.ext
    change P.hom.app M ≫ (Scheme.Modules.pullback τ).map a.hom ≫ v.hom =
      (Scheme.Modules.pullback t).map u.hom ≫ q.hom
    rw [hq, ha, ← path, Category.assoc]
  have hn : P.app N ≪≫ (Scheme.Modules.pullback τ).mapIso b ≪≫ k.symm =
      (Scheme.Modules.pullback t).mapIso d.symm ≪≫ q := by
    unfold q
    change _ = ((Scheme.Modules.pullback t).mapIso d).symm ≪≫ _
    rw [Iso.symm_self_id_assoc]
  have hp := transport_pasting f τ σ t e.symm a b v k.symm u d.symm q q hm hn
  rw [← Category.assoc, ← path, Category.assoc (P.hom.app _), hp,
    Category.assoc, scalar_square t q i j hi hj,
    CategoryTheory.Functor.map_comp, Category.assoc]

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
