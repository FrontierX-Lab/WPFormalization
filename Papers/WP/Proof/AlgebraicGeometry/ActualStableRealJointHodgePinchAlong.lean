import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNode
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGeneratorScale
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedConormalGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetConormalBefore

/-! The canonical map to a marked affine cotangent sends equations to their actual pullbacks. -/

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

open WP.Geometry.GlobalConormal WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked
variable {A : Type} [CommRing A] [Algebra K A]

def along {S X Y : Scheme.{0}} (a : S ⟶ X) (b : S ⟶ Y)
    (u : Y ⟶ X) (h : b ≫ u = a) : conormal a ⟶ conormal b :=
  (Scheme.Modules.pullbackId S).inv.app (conormal a) ≫
    conormalMap a b u (𝟙 _) (h.trans (Category.id_comp _).symm)

theorem along_comp {S X Y Z : Scheme.{0}} (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ Z)
    (u : Y ⟶ X) (v : Z ⟶ Y) (h : b ≫ u = a) (l : c ≫ v = b) :
    along a b u h ≫ along b c v l =
      along a c (v ≫ u) (by rw [← Category.assoc,l,h]) := by
  let r := Scheme.Modules.pullbackId S
  change (𝟭 S.Modules).map (along a b u h) ≫ r.inv.app _ ≫ _ = _
  rw [← Category.assoc,r.inv.naturality,Category.assoc]
  unfold along
  rw [Functor.map_comp,Category.assoc]
  exact congrArg (r.inv.app (conormal a) ≫ ·)
    (ComplexEtale.Forget.Fibre.Vertical.before a b c u (h.trans (Category.id_comp _).symm)
      v (𝟙 _) (l.trans (Category.id_comp _).symm))

private theorem unit_id (X : Scheme.{0}) :
    (unitPullbackIso (𝟙 X)).hom = (Scheme.Modules.pullbackId X).hom.app (unit X) := by
  let D := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)
  let U := Scheme.Modules.pushforwardId X
  have e : (Scheme.Modules.pullbackId X).hom.app (unit X) =
      (D.homEquiv _ _).symm (U.inv.app (unit X)) :=
    (Adjunction.leftAdjointIdIso_hom_app D U (unit X)).trans
      (Adjunction.homEquiv_counit D _ _ _).symm
  rw [e]
  rfl

theorem id_image {X : Scheme.{0}} {M : X.Modules} (s : unit X ⟶ M) :
    sectionImage (𝟙 X) s = s ≫ (Scheme.Modules.pullbackId X).inv.app M := by
  unfold sectionImage
  change _ = (𝟭 X.Modules).map s ≫ _
  rw [(Scheme.Modules.pullbackId X).inv.naturality]
  have h : (unitPullbackIso (𝟙 X)).inv = (Scheme.Modules.pullbackId X).inv.app (unit X) := by
    apply (cancel_mono (unitPullbackIso (𝟙 X)).hom).mp
    rw [Iso.inv_hom_id,unit_id,Iso.inv_hom_id_app]
    rfl
  rw [h]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
