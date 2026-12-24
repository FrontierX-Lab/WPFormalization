import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopProper
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPrestable

/-! The two smooth branches give one split node, with every other point unchanged. -/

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

theorem local_preimage : P.m ⁻¹ᵁ P.w.opensRange = P.V := by
  ext x
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback P.local_id x t ht.symm
    exact hy ▸ y.property
  intro hx
  exact ⟨⟨x,hx⟩,by rw [← P.unchanged]; rfl⟩

theorem mem_off (x : P.Y) : x ∈ P.w.opensRange ↔ x ≠ P.origin := by
  refine ⟨?_,fun h => P.off_origin h⟩
  rintro hx rfl
  have he : a o ∈ P.m ⁻¹ᵁ P.w.opensRange := by
    change P.m (a o) ∈ P.w.opensRange
    rwa [P.first]
  rw [P.local_preimage] at he
  exact ((P.complement _).mp he).1 rfl

theorem point_fibre (x : X) : P.m x = P.origin ↔ x = a o ∨ x = b o := by
  rw [← not_iff_not,not_or,← P.complement,← P.local_preimage]
  exact (P.mem_off _).symm

theorem node : Nonempty (NodeNeighbourhood P.d P.origin) := by
  apply node_open P.d P.j
  rw [P.hd]
  exact actualTwoRationalPointsPinch_nodeNeighbourhood _ _ P.ne

theorem nodal (h : AtWorstNodal q) : AtWorstNodal P.d := by
  intro x
  by_cases hx : x = P.origin
  · rw [hx]
    exact Or.inr P.node
  obtain ⟨y,rfl⟩ := P.off_origin hx
  have ht : AtWorstNodal (P.w ≫ P.d) := by
    rw [← P.unchanged,Category.assoc,P.over_base]
    exact atWorstNodal_openImmersion q P.V.ι h
  rcases ht y with ⟨T,c,hc,t,he,hs⟩ | hn
  · exact Or.inl ⟨T,c ≫ P.w,inferInstance,t,by rw [Scheme.Hom.comp_apply,he],
      by rw [Category.assoc]; exact hs⟩
  exact Or.inr (node_open P.d P.w y hn)

theorem connected (h : PrestableFieldFibre q g) : ConnectedSpace ↥P.Y := by
  let _ := P.onto
  let _ : Nonempty ↥X := ⟨a o⟩
  let _ : ConnectedSpace ↥X :=
    actualFieldScheme_connected_of_groundConstants_surjective q h.constants.surjective
  exact Function.Surjective.connectedSpace P.m.surjective P.m.continuous

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
