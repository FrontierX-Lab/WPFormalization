import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopEqualBranches

/-! Equal branch values give descent on every principal neighbourhood of the node. -/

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
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

open Opposite WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
local notation "res" => openCoefficientRestriction
local notation "J" => P.j.opensRange

theorem chart_image (x : Γ(X,P.m ⁻¹ᵁ J)) (hx : agree a b x) :
    ∃ y, P.m.app J y = x := by
  have h0 : P.base ⁻¹ᵁ J = ⊤ := top_unique fun u _ => ⟨_,rfl⟩
  have he (U : (pt K).Opens) (h : U = ⊤) (ha : U ≤ a ⁻¹ᵁ (P.m ⁻¹ᵁ J))
      (hb : U ≤ b ⁻¹ᵁ (P.m ⁻¹ᵁ J)) :
      a.appLE _ _ ha x = b.appLE _ _ hb x := by subst U; exact hx ha hb
  have ha : P.base ⁻¹ᵁ J ≤ a ⁻¹ᵁ (P.m ⁻¹ᵁ J) := by
    rw [← Scheme.Hom.comp_preimage,P.identify_first]
  have hb : P.base ⁻¹ᵁ J ≤ b ⁻¹ᵁ (P.m ⁻¹ᵁ J) := by
    rw [← Scheme.Hom.comp_preimage,P.identify_second]
  obtain ⟨y,hy⟩ := (P.chart_exact.2.1 x).mp (sub_eq_zero.mpr (he _ h0 ha hb))
  rw [pull,actualGroundStructurePushforwardUnit_app] at hy
  exact ⟨y,hy⟩

theorem basic_image (f : Γ(P.Y,J)) (hf : P.origin ∈ P.Y.basicOpen f)
    (x : Γ(X,P.m ⁻¹ᵁ P.Y.basicOpen f)) (hx : agree a b x) :
    ∃ y, P.m.app (P.Y.basicOpen f) y = x := by
  let V := P.Y.basicOpen f
  let h : V ≤ J := P.Y.basicOpen_le f
  let r := res h
  let s := res (P.m.preimage_mono h)
  let _ := r.toAlgebra
  let _ := s.toAlgebra
  let _ : IsLocalization.Away f Γ(P.Y,V) :=
    (isAffineOpen_opensRange P.j).isLocalization_of_eq_basicOpen f (homOfLE h) rfl
  have hU : IsAffineOpen (P.m ⁻¹ᵁ J) := by rw [← P.preimage]; exact isAffineOpen_opensRange _
  let _ : IsLocalization.Away (P.m.app J f) Γ(X,P.m ⁻¹ᵁ V) :=
    hU.isLocalization_of_eq_basicOpen (P.m.app J f) (homOfLE (P.m.preimage_mono h))
      (Scheme.preimage_basicOpen P.m f)
  obtain ⟨d,t,ht⟩ := IsLocalization.Away.surj (P.m.app J f) x
  change x * s (P.m.app J f) ^ d = s t at ht
  have he : agree a b (s t) := by
    rw [← ht]
    apply agree_mul_pow hx
    apply agree_res
    rw [P.m.app_eq_appLE]
    exact agree_pull _ (P.identify_first.trans P.identify_second.symm) _ _
  have ha : ⊤ ≤ a ⁻¹ᵁ (P.m ⁻¹ᵁ V) := by
    intro u _
    change P.m (a u) ∈ P.Y.basicOpen f
    rwa [Subsingleton.elim u o,P.first]
  have hb : ⊤ ≤ b ⁻¹ᵁ (P.m ⁻¹ᵁ V) := by
    intro u _
    change P.m (b u) ∈ P.Y.basicOpen f
    rwa [Subsingleton.elim u o,P.second]
  obtain ⟨y,hy⟩ := P.chart_image t (agree_extend (P.m.preimage_mono h) ha hb he)
  have hu : IsUnit (r f ^ d) := (IsLocalization.Away.algebraMap_isUnit
    (S := Γ(P.Y,V)) f).pow d
  obtain ⟨u,hu⟩ := hu
  refine ⟨r y * (↑u⁻¹ : Γ(P.Y,V)),?_⟩
  apply ((u.isUnit).map (P.m.app V).hom).mul_right_cancel
  rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hu,map_pow,← res_pull,hy]
  rw [← res_pull]
  exact ht.symm

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
