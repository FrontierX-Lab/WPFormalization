import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchJets
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCotangent
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalAssociated

/-! The two marked cotangent sheaves in the actual field pinching chart. -/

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

open WP.Geometry.SectionConormal.BaseChange

def openMark {X : Scheme.{0}} (f : B →ₐ[K] K) (j : pt B ⟶ X) [IsOpenImmersion j]
    (a : k ⟶ X) [IsClosedImmersion a] (ha : point f ≫ j = a) :
    conormal a ≅ tilde (ModuleCat.of K (RingHom.ker f.toRingHom).Cotangent) := by
  let _ : IsClosedImmersion (point f ≫ j) := by rw [ha]; infer_instance
  let _ := IsClosedImmersion.of_comp (point f) j
  have H : IsPullback (point f) (𝟙 _) j a :=
    IsPullback.of_vert_isIso_mono ⟨ha.trans (Category.id_comp _).symm⟩
  let _ := openConormalMap_isIso a (point f) j (𝟙 _) H.w H
  exact ((Scheme.Modules.pullbackId k).app (conormal a)).symm ≪≫
    asIso (conormalMap a (point f) j (𝟙 _) H.w) ≪≫ affineSectionConormalAssociatedIso f

local notation "F" => tilde.functor (CommRingCat.of K)

def pairSheaf (M N : ModuleCat K) :
    (F).obj (ModuleCat.of K (M × N)) ≅ (F).obj M ⊞ (F).obj N := by
  let _ : (F).IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of K)).isLeftAdjoint
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F)
  exact (F).mapIso (ModuleCat.biprodIsoProd M N).symm ≪≫ (F).mapBiprod M N

set_option maxHeartbeats 1000000 in
-- Compare the two augmentation ideals and their associated sheaves.
def splitSheaf (f g : B →ₐ[K] K) (h : f ≠ g) :
    (F).obj (ModuleCat.of K (RingHom.ker (actualPinchOriginResidue f g).toRingHom).Cotangent) ≅
    (F).obj (ModuleCat.of K (RingHom.ker f.toRingHom).Cotangent) ⊞
      (F).obj (ModuleCat.of K (RingHom.ker g.toRingHom).Cotangent) := by
  rw [← actualPinchOriginIdeal_eq_ker]
  exact (F).mapIso (UniversalSmoothing.GRR.Pinch.split f g h).toModuleIso ≪≫
    pairSheaf (ModuleCat.of K (RingHom.ker f.toRingHom).Cotangent)
      (ModuleCat.of K (RingHom.ker g.toRingHom).Cotangent)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
