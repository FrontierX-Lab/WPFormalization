import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFresh

/-! The moving-point test at every point of a smooth old curve. -/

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

variable {F : StableMarkedCurveFamily k g n} [Smooth F.prestable.projection]

theorem ordinary (hr : 2 < 2 * g + n) (P : Fresh F) : Test hr F P.a := by
  let G := P.family
  let _ : Smooth G.prestable.projection := inferInstanceAs (Smooth F.prestable.projection)
  let _ := Moving.integral G
  let _ := noetherian G
  let E := cartesianStableFamily F (Moving.q G 0)
  have ht : Smooth (𝟙 _ ≫ E.prestable.projection) := by
    rw [Category.id_comp]
    exact inferInstanceAs (Smooth (pullback.snd F.prestable.projection (Moving.q G 0)))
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
    smooth := {
      U := E.prestable.curve
      j := 𝟙 _
      sectionLift := Moving.a G 0
      factor := Category.comp_id _ }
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

theorem test (hr : 2 < 2 * g + n) (p : k ⟶ F.prestable.curve)
    (hp : p ≫ F.prestable.projection = 𝟙 _) : Test hr F p := by
  by_cases h : ∃ t, p = F.prestable.marks t
  · obtain ⟨t,rfl⟩ := h
    exact Moving.moving_tail hr F t
  exact ordinary hr (Fresh.ofPoint F p hp (not_exists.mp h))

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
