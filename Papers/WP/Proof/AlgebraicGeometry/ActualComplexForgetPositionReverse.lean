import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFixed

/-! Reading the inverse reindexed span along a test scheme. -/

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

namespace Fibre.Position

variable {W T S : Scheme.{0}} {q : S ⟶ k} {p : T ⟶ k}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan q p G F W) (w : k ⟶ W)
    {x : k ⟶ S} {y : k ⟶ T} (hx : w ≫ L.left = x) (hy : w ≫ L.right = y)

theorem reindexed_reverse {T' : Scheme.{0}} (u : T' ⟶ (cartesianStableFamily F y).prestable.curve)
    (v : T' ⟶ L.curve)
    (hv : v ≫ L.projection = (u ≫ pullback.snd F.prestable.projection y) ≫ w)
    (he : u ≫ pullback.fst F.prestable.projection y = v ≫ L.toRight) :
    u ≫ (reindexed L w hx hy).iso.inv ≫ pullback.fst G.prestable.projection x =
      v ≫ L.toLeft := by
  subst x y
  let I := L.reindex w
  let t := pullback.lift v (u ≫ pullback.snd F.prestable.projection (w ≫ L.right)) hv
  have h : u ≫ I.rightCart.isoPullback.inv = t := by
    apply I.rightCart.hom_ext
    · rw [Category.assoc,I.rightCart.isoPullback_inv_fst]
      change u ≫ pullback.fst F.prestable.projection (w ≫ L.right) =
        t ≫ pullback.fst L.projection w ≫ L.toRight
      rw [he,← Category.assoc t,pullback.lift_fst]
    rw [Category.assoc,I.rightCart.isoPullback_inv_snd]
    exact (pullback.lift_snd _ _ _).symm
  change u ≫ (I.rightCart.isoPullback.inv ≫ I.leftCart.isoPullback.hom) ≫
    pullback.fst G.prestable.projection I.left = _
  rw [Category.assoc,I.leftCart.isoPullback_hom_fst,← Category.assoc,h]
  change t ≫ pullback.fst L.projection w ≫ L.toLeft = _
  rw [← Category.assoc,pullback.lift_fst]

end Fibre.Position
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
