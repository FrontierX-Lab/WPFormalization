import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchProjections

/-! Projection formulas after the open chart identifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

theorem pair_proj_fst {T U U₁ V V₁ W : (k).Modules} (e : W ≅ T)
    (d : T ≅ U₁ ⊞ V₁) (a : U ≅ U₁) (b : V ≅ V₁) (l : W ⟶ U)
    (h : l ≫ a.hom = e.hom ≫ d.hom ≫ biprod.fst) :
    (e ≪≫ d ≪≫ biprod.mapIso a.symm b.symm).hom ≫ biprod.fst = l := by
  simp only [Iso.trans_hom,biprod.mapIso_hom,Iso.symm_hom,Category.assoc,biprod.map_fst]
  apply (cancel_mono a.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h]

theorem pair_proj_snd {T U U₁ V V₁ W : (k).Modules} (e : W ≅ T)
    (d : T ≅ U₁ ⊞ V₁) (a : U ≅ U₁) (b : V ≅ V₁) (l : W ⟶ V)
    (h : l ≫ b.hom = e.hom ≫ d.hom ≫ biprod.snd) :
    (e ≪≫ d ≪≫ biprod.mapIso a.symm b.symm).hom ≫ biprod.snd = l := by
  simp only [Iso.trans_hom,biprod.mapIso_hom,Iso.symm_hom,Category.assoc,biprod.map_snd]
  apply (cancel_mono b.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
