import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphFunction

/-! Coherence for iterated comparisons of a conormal map on two distinct base changes. -/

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


theorem conormal_chain {S T U V W X : Scheme.{0}}
    (σ : S ⟶ V) (τ : T ⟶ W) (η : U ⟶ X)
    (f : W ⟶ V) (b : T ⟶ S) (hf : τ ≫ f = b ≫ σ)
    (l : X ⟶ W) (a : U ⟶ T) (hl : η ≫ l = a ≫ τ)
    (j : X ⟶ V) (c : U ⟶ S) (hj : η ≫ j = c ≫ σ)
    (he : l ≫ f = j) (hc : a ≫ b = c) :
    (Pbk a).map (conormalMap σ τ f b hf) ≫ conormalMap τ η l a hl =
      (Scheme.Modules.pullbackComp a b).hom.app (conormal σ) ≫
        (Scheme.Modules.pullbackCongr hc).hom.app (conormal σ) ≫ conormalMap σ η j c hj := by
  subst j c
  rw [conormal_comp]
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

namespace Graph

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {i : Index Z}
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    {u : P.curve (F.onIndex i) x ⟶ C}
    {R : Type} [CommRing R] {m : aff R ⟶ (F i).chart.W} {b : aff R ⟶ k}
    (G : Graph F i u m b)



theorem centre {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x)
    (a : k ⟶ aff R) (ha : a ≫ m = (F i).point z) (hb : a ≫ b = 𝟙 _) :
    a ≫ G.location = (overPoint F i u hz h).point := by
  let l := pullback.lift (𝟙 _) (C.prestable.projection ≫ a)
    (show 𝟙 _ ≫ C.prestable.projection = (C.prestable.projection ≫ a) ≫ b by
      rw [Category.assoc,hb,Category.comp_id,Category.id_comp])
  have hl : l ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have hp : l ≫ pullback.snd _ _ = C.prestable.projection ≫ a := pullback.lift_snd _ _ _
  have hs := G.specialise hz h a ha l hl hp
  rw [location,← Category.assoc,← hs,Category.assoc,hl,Category.comp_id]

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
