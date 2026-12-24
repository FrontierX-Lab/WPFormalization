import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphCentre

/-! Restriction of an actual graph chart along any base morphism. -/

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
    {U : Scheme.{0}} {m : U ⟶ (F i).chart.W} {b : U ⟶ k}
    (G : Graph F i u m b)

theorem pull {V : Scheme.{0}} (w : V ⟶ U) :
    ∃ D : Graph F i u (w ≫ m) (w ≫ b),
      D.s ≫ pullback.fst C.prestable.projection (w ≫ b) =
        w ≫ G.s ≫ pullback.fst C.prestable.projection b := by
  let p := C.prestable.projection
  let r := pullback.fst p b
  let q := pullback.snd p b
  let r' := pullback.fst p (w ≫ b)
  let q' := pullback.snd p (w ≫ b)
  let L := (F i).chart.span
  let _ := reduced_piece Q i
  have A : IsPullback r q p b := IsPullback.of_hasPullback _ _
  have B : IsPullback r' q' p (w ≫ b) := IsPullback.of_hasPullback _ _
  let l := A.lift r' (q' ≫ w) (B.w.trans (Category.assoc _ _ _).symm)
  have hl : l ≫ r = r' := A.lift_fst _ _ _
  have hl' : l ≫ q = q' ≫ w := A.lift_snd _ _ _
  have H : IsPullback l q' q w := IsPullback.of_right (hl.symm ▸ B) hl' A
  let s := H.lift (w ≫ G.s) (𝟙 V)
    (by rw [Category.assoc,show G.s ≫ q = _ from G.sec,Category.comp_id,Category.id_comp])
  have hs : s ≫ l = w ≫ G.s := H.lift_fst _ _ _
  have hq : s ≫ q' = 𝟙 _ := H.lift_snd _ _ _
  have ht := H.paste_horiz G.cart
  rw [← Category.assoc w] at ht
  refine ⟨⟨l ≫ G.f,s,hq,ht,?_,?_⟩,?_⟩
  · rw [← Category.assoc,hs,Category.assoc,G.square]
    simp only [Category.assoc]
  · intro z hz h a ha t ht ht'
    rw [← Category.assoc]
    apply G.point hz h (a ≫ w) ((Category.assoc _ _ _).trans ha)
    · rw [Category.assoc,show l ≫ _ = _ from hl]
      exact ht
    rw [Category.assoc,show l ≫ _ = _ from hl',← Category.assoc,ht',Category.assoc]
  change s ≫ r' = w ≫ G.s ≫ r
  rw [← hl,← Category.assoc,hs,Category.assoc]

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
