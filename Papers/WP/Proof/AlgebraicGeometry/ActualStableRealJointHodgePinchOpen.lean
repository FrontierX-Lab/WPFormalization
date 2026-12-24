import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchAlong

/-! Composition of actual section conormal maps on the normalization chart. -/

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

theorem openMark_read {X : Scheme.{0}} (f : B →ₐ[K] K) (j : pt B ⟶ X) [IsOpenImmersion j]
    (a : k ⟶ X) [IsClosedImmersion a] (ha : point f ≫ j = a) :
    (openMark f j a ha).hom =
      along a (point f) j ha ≫ (affineSectionConormalAssociatedIso f).hom := by
  unfold openMark along
  rw [Iso.trans_hom,Iso.trans_hom,Category.assoc]
  rfl

theorem along_same {S X Y : Scheme.{0}} (a : S ⟶ X) (b : S ⟶ Y)
    (u v : Y ⟶ X) (h : b ≫ u = a) (l : b ≫ v = a) (e : u = v) :
    along a b u h = along a b v l := by
  subst v
  rfl

theorem along_square {S X Y U V : Scheme.{0}}
    (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ U) (d : S ⟶ V)
    (m : Y ⟶ X) (j : U ⟶ X) (u : V ⟶ Y) (f : V ⟶ U)
    (hm : b ≫ m = a) (hj : c ≫ j = a) (hu : d ≫ u = b) (hf : d ≫ f = c)
    (he : u ≫ m = f ≫ j) :
    along a b m hm ≫ along b d u hu = along a c j hj ≫ along c d f hf := by
  rw [along_comp,along_comp]
  exact along_same _ _ _ _ _ _ he

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
