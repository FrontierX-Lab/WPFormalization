import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSectionOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFixed

/-! Transporting the old total curve along a fixed chart of the projection. -/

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

variable {W S T : Scheme.{0}} {p : S ⟶ k} {q : T ⟶ k}
  {G : StableMarkedCurveFamily S g n} {H : StableMarkedCurveFamily T g n}
  (L : MarkedChartSpan p q G H W)

theorem reindexed_left {w : k ⟶ W} {x : k ⟶ S} {y : k ⟶ T}
    (hx : w ≫ L.left = x) (hy : w ≫ L.right = y)
    {U : Scheme.{0}} (a : U ⟶ (cartesianStableFamily H y).prestable.curve)
    (v : U ⟶ L.curve)
    (hv : v ≫ L.toRight = a ≫ pullback.fst H.prestable.projection y)
    (hp : v ≫ L.projection = a ≫ pullback.snd H.prestable.projection y ≫ w) :
    v ≫ L.toLeft = a ≫ (reindexed L w hx hy).iso.inv ≫ pullback.fst G.prestable.projection x := by
  subst x y
  let I := L.reindex w
  let t := pullback.lift v (a ≫ pullback.snd H.prestable.projection (w ≫ L.right))
    (hp.trans (Category.assoc _ _ _).symm)
  have hh : a ≫ I.rightCart.isoPullback.inv = t := by
    apply I.rightCart.hom_ext
    · rw [Category.assoc,I.rightCart.isoPullback_inv_fst]
      change a ≫ pullback.fst H.prestable.projection (w ≫ L.right) =
        t ≫ pullback.fst L.projection w ≫ L.toRight
      rw [← hv,← Category.assoc t,pullback.lift_fst]
    rw [Category.assoc,I.rightCart.isoPullback_inv_snd]
    exact (pullback.lift_snd _ _ _).symm
  change _ = a ≫ (I.rightCart.isoPullback.inv ≫ I.leftCart.isoPullback.hom) ≫
    pullback.fst G.prestable.projection I.left
  rw [Category.assoc,I.leftCart.isoPullback_hom_fst,← Category.assoc,hh]
  change _ = t ≫ pullback.fst L.projection w ≫ L.toLeft
  rw [← Category.assoc,pullback.lift_fst]

variable {C : StableMarkedCurveFamily k g n} {y : k ⟶ T}
    (u : cartesianStableFamily H y ⟶ C) {U : Scheme.{0}}
    (m : U ⟶ W) (b : U ⟶ k) (hm : m ≫ L.right = b ≫ y)

theorem bridge (hm : m ≫ L.right = b ≫ y) :
    ∃ v : pullback C.prestable.projection b ⟶ L.curve,
      v ≫ L.toRight = pullback.fst _ _ ≫ u.iso.inv ≫ pullback.fst H.prestable.projection y ∧
      v ≫ L.projection = pullback.snd _ _ ≫ m ∧
      IsPullback (v ≫ L.toLeft) (pullback.snd _ _) G.prestable.projection (m ≫ L.left) := by
  have h₁ := (FreshMark.ofMarkedIso (F := H) (b := y) u.symm).1
  have h := (IsPullback.of_hasPullback C.prestable.projection b).paste_horiz h₁
  rw [← hm] at h
  let v := L.rightCart.lift _ _ (h.w.trans (Category.assoc _ _ _).symm)
  have hv : v ≫ L.toRight = _ := L.rightCart.lift_fst _ _ _
  have hp : v ≫ L.projection = _ := L.rightCart.lift_snd _ _ _
  refine ⟨v,hv,hp,?_⟩
  exact (IsPullback.of_right (hv.symm ▸ h) hp L.rightCart).paste_horiz L.leftCart

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
