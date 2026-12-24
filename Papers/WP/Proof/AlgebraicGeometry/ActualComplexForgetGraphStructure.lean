import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphBridge

/-! The contracted point over an atlas fibre is a section of the constant old curve. -/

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


open Position


variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) x ⟶ C)
    {U : Scheme.{0}} (m : U ⟶ (F i).chart.W) (b : U ⟶ k)

def overPoint {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x) :
    Lift hr C := F.fixed i hz (eqToHom (congrArg (P.curve (F.onIndex i)) h) ≫ u)

structure Graph where
  f : pullback C.prestable.projection b ⟶ (old (stableSystem hr) Q i).family.prestable.curve
  s : U ⟶ pullback C.prestable.projection b
  sec : s ≫ pullback.snd C.prestable.projection b = 𝟙 _
  cart : IsPullback f (pullback.snd C.prestable.projection b)
    (old (stableSystem hr) Q i).family.prestable.projection (m ≫ (F i).chart.span.left)
  square : letI := reduced_piece Q i
           s ≫ f = (m ≫ (F i).chart.span.left) ≫ mark hr (Q.family i)
  point : ∀ {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x)
    (a : k ⟶ U), a ≫ m = (F i).point z →
      ∀ t : C.prestable.curve ⟶ pullback C.prestable.projection b,
        t ≫ pullback.fst _ _ = 𝟙 _ → t ≫ pullback.snd _ _ = C.prestable.projection ≫ a →
          t ≫ f = (overPoint F i u hz h).previous


namespace Graph

variable {F i u m b} (G : Graph F i u m b) {z : Model e}
  (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x)

theorem specialise (a : k ⟶ U) (ha : a ≫ m = (F i).point z)
    (t : C.prestable.curve ⟶ pullback C.prestable.projection b)
    (ht : t ≫ pullback.fst _ _ = 𝟙 _) (ht' : t ≫ pullback.snd _ _ = C.prestable.projection ≫ a) :
    (overPoint F i u hz h).point ≫ t = a ≫ G.s := by
  let B := overPoint F i u hz h
  let _ := reduced_piece Q i
  apply G.cart.hom_ext
  · rw [Category.assoc,G.point hz h a ha t ht ht',Category.assoc,G.square,← Category.assoc a,
      ← Category.assoc a,ha,(F i).left _ hz]
    exact B.marked_square.w
  rw [Category.assoc,ht',← Category.assoc,
    show (overPoint F i u hz h).point ≫ _ = _ from B.section_eq,
    Category.id_comp,Category.assoc,G.sec,Category.comp_id]

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
