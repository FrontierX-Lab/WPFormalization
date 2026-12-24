import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCechCover

/-! Exactness on the distinguished chart of the actual pinched curve. -/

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

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

abbrev base := point (z) ≫ P.j

abbrev pull := actualGroundStructurePushforwardUnit P.d P.m
abbrev jump := actualGroundStructurePushforwardMap P.d P.m P.base a P.identify_first -
  actualGroundStructurePushforwardMap P.d P.m P.base b P.identify_second

theorem preimage : P.u.opensRange = P.m ⁻¹ᵁ P.j.opensRange := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨p y,congrArg (fun t => t y) P.local_map.w.symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback P.local_map x y hy.symm
  exact ⟨t,ht⟩

private theorem base_top : P.base ⁻¹ᵁ P.j.opensRange = ⊤ :=
  top_unique fun x _ => ⟨point (z) x,rfl⟩

theorem chart_exact : sectionExact P.pull P.jump P.j.opensRange := by
  let U := P.j.opensRange
  let V := P.m ⁻¹ᵁ U
  let W := P.base ⁻¹ᵁ U
  have hj : ⊤ ≤ P.j ⁻¹ᵁ U := fun x _ => ⟨x,rfl⟩
  have hu : ⊤ ≤ P.u ⁻¹ᵁ V := fun x _ => P.preimage.le (Set.mem_range_self x)
  have hw : ⊤ ≤ 𝟙 (pt K) ⁻¹ᵁ W := fun x _ => ⟨point (z) x,rfl⟩
  let r := read P.j U hj
  let s := read P.u V hu
  let t := read (𝟙 (pt K)) W hw
  have he : Scheme.Hom.opensRange (𝟙 (pt K)) = W := by
    rw [show W = ⊤ from P.base_top]
    exact top_unique fun x _ => ⟨x,rfl⟩
  refine transport P.f P.l P.ne (P.pull.hom.app (op U)) (P.jump.hom.app (op U))
    r s t (read_bijective _ hj rfl) (read_bijective _ hu P.preimage)
      (read_bijective _ hw he) ?_ ?_ (map_zero (CommRingCat.Hom.hom t))
  · intro x
    rw [pull,actualGroundStructurePushforwardUnit_app,P.m.app_eq_appLE]
    exact read_restrict P.u P.j P.m (algebraMap D P.ring) P.local_map.w hu hj le_rfl x
  intro y
  have ha : W ≤ a ⁻¹ᵁ V := by unfold W V; rw [← Scheme.Hom.comp_preimage,P.identify_first]
  have hb : W ≤ b ⁻¹ᵁ V := by unfold W V; rw [← Scheme.Hom.comp_preimage,P.identify_second]
  change t (a.appLE V W ha y - b.appLE V W hb y) = _
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (read_restrict (𝟙 _) P.u a P.f.toRingHom
      ((Category.id_comp _).trans P.a_eq.symm) hw hu ha y)
    (read_restrict (𝟙 _) P.u b P.l.toRingHom
      ((Category.id_comp _).trans P.b_eq.symm) hw hu hb y)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
