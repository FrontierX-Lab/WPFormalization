import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCech
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundStructurePushforward

/-! Read actual restrictions of affine chart sections in their underlying rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)

variable {A C : Type} [CommRing A] [CommRing C]

def read (i : pt A ⟶ X) (U : X.Opens) (hi : ⊤ ≤ i ⁻¹ᵁ U) : Γ(X,U) ⟶ CommRingCat.of A :=
  i.appLE U ⊤ hi ≫ (Scheme.ΓSpecIso _).hom

theorem read_bijective (i : pt A ⟶ X) [IsOpenImmersion i]
    {U : X.Opens} (hi : ⊤ ≤ i ⁻¹ᵁ U) (he : i.opensRange = U) :
    Function.Bijective (read i U hi) := by
  have hs : i ''ᵁ ⊤ = U := i.image_top_eq_opensRange.trans he
  clear he
  subst U
  rw [read,← i.appIso_hom' ⊤]
  exact (i.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.bijective

theorem read_top : Function.Bijective (read (𝟙 (pt A)) ⊤ le_top) :=
  read_bijective _ _ (top_unique (fun x _ => ⟨x,rfl⟩))

theorem read_restrict (i : pt A ⟶ X) (j : pt C ⟶ Y) (m : X ⟶ Y) (f : C →+* A)
    (h : i ≫ m = Spec.map (CommRingCat.ofHom f) ≫ j) {U : X.Opens} {V : Y.Opens}
    (hi : ⊤ ≤ i ⁻¹ᵁ U) (hj : ⊤ ≤ j ⁻¹ᵁ V) (hm : U ≤ m ⁻¹ᵁ V) (s : Γ(Y,V)) :
    read i U hi (m.appLE V U hm s) = f (read j V hj s) := by
  have he : m.appLE V U hm ≫ read i U hi = read j V hj ≫ CommRingCat.ofHom f := by
    rw [read,read,← Category.assoc,Scheme.Hom.appLE_comp_appLE,
      Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
    change _ = (j.appLE V ⊤ hj ≫ (Spec.map (CommRingCat.ofHom f)).app ⊤) ≫ _
    rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
    congr 2
  exact ConcreteCategory.congr_hom he s

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
