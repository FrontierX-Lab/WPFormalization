import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledFrameSectionImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPullbackFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFramePasting

/-! The induced marked cotangent frames are compatible with iterated base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence

theorem pasted_sectionImage {S X Y U V W A : Scheme.{0}}
    (u : S ⟶ X) (v : U ⟶ Y) (w : V ⟶ W) (z : V ⟶ A)
    (p : U ⟶ S) (t : V ⟶ U)
    (a : Y ⟶ X) (b : A ⟶ Y) (c : W ⟶ X) (d : A ⟶ W)
    (ha : v ≫ a = p ≫ u) (hb : z ≫ b = t ≫ v)
    (hc : w ≫ c = (t ≫ p) ≫ u) (hd : z ≫ d = 𝟙 V ≫ w)
    (hq : b ≫ a = d ≫ c) (r : unit S ≅ conormal u) :
    (sectionImage (t ≫ p) r.hom ≫ conormalMap u w c _ hc) ≫
      (Scheme.Modules.pullbackId _).inv.app (conormal w) ≫ conormalMap w z d _ hd =
    sectionImage t (sectionImage p r.hom ≫ conormalMap u v a _ ha) ≫
      conormalMap v z b _ hb := by
  rw [← framePullback_hom, ← framePullback_hom]
  rw [Category.assoc, ComplexEtale.conormal_post]
  exact (ComplexEtale.paste_frame_eq u v z a p ha b t hb r hq rfl
    (by rw [← Category.assoc, hd, Category.id_comp, hc])).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne
