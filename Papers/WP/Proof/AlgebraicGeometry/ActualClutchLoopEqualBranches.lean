import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! A regular function whose two restrictions coincide remains compatible on smaller opens. -/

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
open Opposite
local notation "res" => openCoefficientRestriction
variable {a b : pt K ⟶ X}

def agree (a b : pt K ⟶ X) {U : X.Opens} (s : Γ(X,U)) : Prop :=
  ∀ (ha : ⊤ ≤ a ⁻¹ᵁ U) (hb : ⊤ ≤ b ⁻¹ᵁ U), a.appLE U ⊤ ha s = b.appLE U ⊤ hb s

theorem agree_pull (m : X ⟶ Y) (h : a ≫ m = b ≫ m) {U : Y.Opens} {V : X.Opens}
    (hv : V ≤ m ⁻¹ᵁ U) (s : Γ(Y,U)) : agree a b (m.appLE U V hv s) := by
  intro ha hb
  change (m.appLE U V hv ≫ a.appLE V ⊤ ha) s = (m.appLE U V hv ≫ b.appLE V ⊤ hb) s
  rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun t : Γ(Y,U) ⟶ Γ(pt K,⊤) => t s)
    (show (a ≫ m).appLE U ⊤ _ = (b ≫ m).appLE U ⊤ _ from by simp only [h])

theorem agree_res {U V : X.Opens} (h : V ≤ U) {s : Γ(X,U)}
    (hs : agree a b s) : agree a b (res h s) := by
  intro ha hb
  change (X.presheaf.map (homOfLE h).op ≫ a.appLE V ⊤ ha) s =
    (X.presheaf.map (homOfLE h).op ≫ b.appLE V ⊤ hb) s
  rw [Scheme.Hom.map_appLE,Scheme.Hom.map_appLE]
  exact hs (ha.trans (a.preimage_mono h)) (hb.trans (b.preimage_mono h))

theorem agree_extend {U V : X.Opens} (h : V ≤ U) (ha : ⊤ ≤ a ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ V)
    {s : Γ(X,U)} (hs : agree a b (res h s)) : agree a b s := by
  have he := hs ha hb
  change (X.presheaf.map (homOfLE h).op ≫ a.appLE V ⊤ ha) s =
    (X.presheaf.map (homOfLE h).op ≫ b.appLE V ⊤ hb) s at he
  rw [Scheme.Hom.map_appLE,Scheme.Hom.map_appLE] at he
  exact fun _ _ => he

theorem agree_mul_pow {U : X.Opens} {s t : Γ(X,U)} (hs : agree a b s)
    (ht : agree a b t) (d : ℕ) : agree a b (s * t ^ d) := by
  intro ha hb
  rw [map_mul,map_pow,map_mul,map_pow,hs ha hb,ht ha hb]

theorem res_pull (m : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (s : Γ(Y,U)) :
    res (m.preimage_mono h) (m.app U s) = m.app V (res h s) :=
  (ConcreteCategory.congr_hom (m.naturality (homOfLE h).op) s).symm

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
