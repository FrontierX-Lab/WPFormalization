import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNode

/-! Projection maps of the two marked cotangent factors. -/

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

local notation "F" => tilde.functor (CommRingCat.of K)

theorem pairSheaf_fst (M N : ModuleCat K) :
    (pairSheaf M N).hom ≫ biprod.fst = (F).map (ModuleCat.ofHom (LinearMap.fst K M N)) := by
  let _ : (F).IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of K)).isLeftAdjoint
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F)
  unfold pairSheaf
  rw [Iso.trans_hom,Functor.mapBiprod_hom,Category.assoc,biprod.lift_fst,
    Functor.mapIso_hom,Iso.symm_hom,← Functor.map_comp,ModuleCat.biprodIsoProd_inv_comp_fst]

theorem pairSheaf_snd (M N : ModuleCat K) :
    (pairSheaf M N).hom ≫ biprod.snd = (F).map (ModuleCat.ofHom (LinearMap.snd K M N)) := by
  let _ : (F).IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of K)).isLeftAdjoint
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F)
  unfold pairSheaf
  rw [Iso.trans_hom,Functor.mapBiprod_hom,Category.assoc,biprod.lift_snd,
    Functor.mapIso_hom,Iso.symm_hom,← Functor.map_comp,ModuleCat.biprodIsoProd_inv_comp_snd]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
