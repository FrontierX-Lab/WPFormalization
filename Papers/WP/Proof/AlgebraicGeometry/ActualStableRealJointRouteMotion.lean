import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarkMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionTest

/-! The moving-point test at the regular points of a nodal old curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

variable {F : StableMarkedCurveFamily k g n}

open SmoothingDensity
local notation "o" => IsLocalRing.closedPoint ℂ

def freshRegular (p : k ⟶ F.prestable.curve) (hp : p ≫ F.prestable.projection = 𝟙 _)
    (h : ∀ i, p ≠ F.prestable.marks i) (hs : SmoothAt F.prestable.projection (p o)) :
    Fresh F where
  a := p
  sec := hp
  smooth := by
    classical
    let q := F.prestable.projection
    let _ := F.prestable.lfp
    let _ := smoothLocus_openRestriction_smooth q
    have hr : Set.range p ⊆ Set.range q.smoothLocus.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x o]
      obtain ⟨P, j, hj, z, hz, hq⟩ := hs
      let _ : Smooth (j ≫ q) := SmoothOfRelativeDimension.smooth 1 _
      rw [← hz]
      change z ∈ j ⁻¹ᵁ q.smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
      trivial
    exact {
      U := _
      j := q.smoothLocus.ι
      sectionLift := IsOpenImmersion.lift _ _ hr
      factor := IsOpenImmersion.lift_fac _ _ _ }
  apart := by
    let _ := F.prestable.proper
    intro i
    rw [Set.disjoint_left]
    rintro _ hw ⟨z,rfl⟩
    exact avoid_mark F.prestable.projection p _ hp
      (F.prestable.section_eq i) (𝟙 k) (by simpa using h i) z hw

theorem ordinary_regular (hr : 2 < 2 * g + n) (P : Fresh F) : Test hr F P.a := by
  let G := P.family
  let _ := Moving.mark_integral G 0
  let _ := noetherian G
  let E := cartesianStableFamily F (Moving.q G 0)
  let _ := F.prestable.lfp
  let _ := smoothLocus_openRestriction_smooth F.prestable.projection
  have hq : ∀ y, Moving.m G 0 y ∈ F.prestable.projection.smoothLocus := by
    intro y
    have hs : Moving.m G 0 y ⤳ Moving.z G 0 := by
      have hu : Moving.m G 0 y ∈ Set.range (Moving.m G 0) := Set.mem_range_self _
      rw [Moving.m,Scheme.range_fromSpecStalk] at hu
      exact hu
    apply hs.mem_open F.prestable.projection.smoothLocus.isOpen
    change P.a o ∈ F.prestable.projection.smoothLocus
    let T := P.smooth
    let _ := T.open_j
    let _ := T.smooth
    rw [← T.factor, Scheme.Hom.comp_apply]
    change T.sectionLift o ∈ T.j ⁻¹ᵁ F.prestable.projection.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  have ha : ∀ i, Disjoint (Set.range (Moving.a G 0)) (Set.range (E.prestable.marks i)) := by
    intro i
    let _ := stableMarked_section_isClosedImmersion F i
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    have hm : Moving.m G 0 u ∈ Set.range (F.prestable.marks i) := by
      have hl : Moving.a G 0 ≫ pullback.fst F.prestable.projection (Moving.q G 0) = Moving.m G 0 :=
        pullback.lift_fst _ _ _
      have h₁ := cartesianMarks_fst _ (Moving.q G 0) _ F.prestable.section_eq i
      change E.prestable.marks i ≫ _ = _ at h₁
      refine ⟨Moving.q G 0 v,?_⟩
      rw [← Scheme.Hom.comp_apply,← h₁,Scheme.Hom.comp_apply,hv]
      exact congrArg (fun f : Moving.V G 0 ⟶ F.prestable.curve => f u) hl
    have hs : Moving.m G 0 u ⤳ Moving.z G 0 := by
      have hu : Moving.m G 0 u ∈ Set.range (Moving.m G 0) := Set.mem_range_self _
      rw [Moving.m,Scheme.range_fromSpecStalk] at hu
      exact hu
    exact (Set.disjoint_left.mp (P.apart i)) (Set.mem_range_self _) (hs.mem_closed
      (F.prestable.marks i).isClosedEmbedding.isClosed_range hm)
  let T : Fresh E := {
    a := Moving.a G 0
    sec := Moving.section_eq G 0
    smooth := Deligne.Adjunction.regularGraph F (Moving.m G 0) hq
    apart := ha }
  obtain ⟨v,hv,hb,hn⟩ := Jet.direction G 0
  obtain ⟨y,hy,he⟩ := Jet.stalk v (Moving.mark G 0) hv
  have h₁ : T.a ≫ pullback.fst F.prestable.projection (Moving.q G 0) = Moving.m G 0 :=
    pullback.lift_fst _ _ _
  refine fresh_test hr P.a (Moving.q G 0) T (Moving.x G 0) (Moving.base G 0) ?_ y hy ?_ ?_
  · rw [h₁,Moving.xm]
    rfl
  · rw [Moving.q,← Category.assoc,he,hb]
  rw [h₁,he]
  exact hn

theorem test_regular (hr : 2 < 2 * g + n) (p : k ⟶ F.prestable.curve)
    (hp : p ≫ F.prestable.projection = 𝟙 _) (hs : SmoothAt F.prestable.projection (p o)) :
    Test hr F p := by
  by_cases h : ∃ t, p = F.prestable.marks t
  · obtain ⟨t,rfl⟩ := h
    exact Moving.mark_motion hr F t
  exact ordinary_regular hr (freshRegular p hp (not_exists.mp h) hs)

end Position
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
