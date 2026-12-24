import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover

/-! Reindex an individual point of a marked comparison span. -/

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

open Metric

namespace Position

variable {W T S : Scheme.{0}} {q : S ⟶ k} {p : T ⟶ k}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan q p G F W) (w : k ⟶ W)
    {x : k ⟶ S} {y : k ⟶ T} (hx : w ≫ L.left = x) (hy : w ≫ L.right = y)

theorem reindexed_single (v : k ⟶ L.curve) (hv : v ≫ L.projection = w)
    (u : k ⟶ (cartesianStableFamily G x).prestable.curve)
    (hp : u ≫ pullback.snd G.prestable.projection x = 𝟙 _)
    (he : u ≫ pullback.fst G.prestable.projection x = v ≫ L.toLeft) :
    u ≫ (reindexed L w hx hy).iso.hom ≫ pullback.fst F.prestable.projection y =
      v ≫ L.toRight := by
  subst x y
  let I := L.reindex w
  let t := pullback.lift v (𝟙 k)
    (show v ≫ L.projection = 𝟙 _ ≫ w by
      rw [hv,Category.id_comp])
  have h : u ≫ I.leftCart.isoPullback.inv = t := by
    apply I.leftCart.hom_ext
    · rw [Category.assoc,I.leftCart.isoPullback_inv_fst]
      change u ≫ pullback.fst G.prestable.projection (w ≫ L.left) =
        t ≫ pullback.fst L.projection w ≫ L.toLeft
      rw [he,← Category.assoc t,pullback.lift_fst]
    rw [Category.assoc,I.leftCart.isoPullback_inv_snd]
    exact hp.trans (pullback.lift_snd _ _ _).symm
  change u ≫ (I.leftCart.isoPullback.inv ≫ I.rightCart.isoPullback.hom) ≫
    pullback.fst F.prestable.projection I.right = _
  rw [Category.assoc,I.rightCart.isoPullback_hom_fst,← Category.assoc,h]
  change t ≫ pullback.fst L.projection w ≫ L.toRight = _
  rw [← Category.assoc,pullback.lift_fst]

end Position

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
