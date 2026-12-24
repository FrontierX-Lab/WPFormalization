import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphSquare

/-! Specialization of the actual graph derivative to the intrinsic cotangent scalar. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

namespace Graph

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {i : Index Z}
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    {u : P.curve (F.onIndex i) x ⟶ C}
    {R : Type} [CommRing R] {m : aff R ⟶ (F i).chart.W} {b : aff R ⟶ k}
    (G : Graph F i u m b)



variable [Smooth C.prestable.projection] (H : G.tested)

set_option maxHeartbeats 1300000 in
-- Factor the graph frame through the conormal of the constant family and pull both steps.
theorem coeff_number (r : C.prestable.curve) (h : ⊤ ≤ G.location ⁻¹ᵁ ((atlas C) r).originalOpen)
    {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (hx : F.onChart i z = x)
    (a : k ⟶ aff R) (ha : a ≫ m = (F i).point z) (hb : a ≫ b = 𝟙 _)
    (ht : ⊤ ≤ (overPoint F i u hz hx).point ⁻¹ᵁ ((atlas C) r).originalOpen) :
    complexPointEval a (G.coeff H r h) =
      number (overPoint F i u hz hx) ((Q i).frames 0) r ht := by
  let _ := reduced_piece Q i
  let _ := separated C
  let B := overPoint F i u hz hx
  have hc : a ≫ m ≫ (F i).chart.span.left = B.x := by
    rw [← Category.assoc,ha]
    exact (F i).left _ hz
  let l := pullback.lift (𝟙 _) (C.prestable.projection ≫ a)
    (show 𝟙 _ ≫ C.prestable.projection = (C.prestable.projection ≫ a) ≫ b by
      rw [Category.assoc,hb,Category.comp_id,Category.id_comp])
  have hl : l ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have hp : l ≫ pullback.snd _ _ = C.prestable.projection ≫ a := pullback.lift_snd _ _ _
  have he : B.point ≫ l = a ≫ G.s := G.specialise hz hx a ha l hl hp
  have hj : l ≫ G.f = B.previous := G.point hz hx a ha l hl hp
  have hw : a ≫ G.location = B.point := G.centre hz hx a ha hb
  have hc₁ := graph_square C b G.s G.sec a l B.point B.section_eq hl hp he
  have hc₂ : conormalMap G.s B.point l a he ≫ (pointAdjunction C B.point B.section_eq).hom =
      (Pbk a).map (graphAdjunction C b G.s G.sec).hom ≫
        (Scheme.Modules.pullbackComp a G.location).hom.app (K C) ≫
        (Scheme.Modules.pullbackCongr hw).hom.app (K C) := hc₁
  let J := G.comparison H
  let I := oldIso B
  have hc₀ := conormal_chain (mark hr (Q.family i)) G.s B.point G.f _ G.square
    l a he B.previous B.x B.marked_square.w hj hc
  let σ := mark hr (Q.family i)
  have HH : (Pbk a).map J.hom ≫ (Scheme.Modules.pullbackComp a G.location).hom.app (K C) ≫
      (Scheme.Modules.pullbackCongr hw).hom.app (K C) =
      (Scheme.Modules.pullbackComp a (m ≫ (F i).chart.span.left)).hom.app (conormal σ) ≫
        (Scheme.Modules.pullbackCongr hc).hom.app (conormal σ) ≫ I.hom := by
    change (Pbk a).map (conormalMap σ G.s G.f _ G.square ≫
      (graphAdjunction C b G.s G.sec).hom) ≫ _ =
      _ ≫ _ ≫ conormalMap σ B.point B.previous B.x B.marked_square.w ≫
        (pointAdjunction C B.point B.section_eq).hom
    rw [Functor.map_comp,Category.assoc,← hc₂,← Category.assoc]
    exact (congrArg (· ≫ (pointAdjunction C B.point B.section_eq).hom) hc₀).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  have H' := Omega.value_comp (change (A := Q.family i) hr ((Q i).frames 0)) J I a hc hw HH
  have hp' := Omega.pull (atlas C) r G.location h _ a B.point ht hw _ H'
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hp'.symm

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
