import Papers.WP.Proof.AlgebraicGeometry.ActualNodeEtaleCoefficientChange
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleFieldPointOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original geometric nodality criterion through an étale coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry

namespace WP.Geometry.Prestable

/-- A nodal point on an actual open restriction has the same geometric
alternative on the original field curve. -/
theorem actualNodalPoint_of_openLift {K : Type} [Field K] {X Z : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (j : Z ⟶ X) [IsOpenImmersion j] (z : Z)
    (h : SmoothAt (j ≫ q) z ∨ Nonempty (NodeNeighbourhood (j ≫ q) z)) :
    SmoothAt q (j z) ∨ Nonempty (NodeNeighbourhood q (j z)) := by
  rcases h with ⟨W, i, hi, w, hw, hs⟩ | hn
  · let : IsOpenImmersion i := hi
    exact Or.inl ⟨W, i ≫ j, inferInstance, w, by rw [Scheme.Hom.comp_apply, hw],
      by simpa only [Category.assoc] using hs⟩
  · obtain ⟨c⟩ := hn
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    exact Or.inr ⟨{
      U := c.U
      toCurve := c.toCurve ≫ j
      toNode := c.toNode
      point := c.point
      curve_point := by rw [Scheme.Hom.comp_apply, c.curve_point]
      origin_point := c.origin_point
      ground_square := by simpa only [Category.assoc] using c.ground_square
    }⟩

/-- After passing to the original base through an actual étale map, every
field fibre remains nodal. The étale coefficient fibres are covered by
actual open single-field charts, whose field ground maps are étale. -/
theorem actualNodalProjection_compEtaleBase {X S Y : Scheme.{0}}
    (f : X ⟶ S) (v : S ⟶ Y) [Etale v]
    (H : ∀ (L : Type) [Field L] (a : Spec (CommRingCat.of L) ⟶ S), AtWorstNodal (pullback.snd f a))
    {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y) :
    AtWorstNodal (pullback.snd (f ≫ v) t) := by
  let W := pullback v t
  let a := pullback.fst v t
  let p := pullback.snd v t
  let Q := pullback f a
  let g := pullback.snd f a
  let e := pullbackRightPullbackFstIso v t f
  let r := pullback.snd (f ≫ v) t
  have he : e.hom ≫ r = g ≫ p := pullbackRightPullbackFstIso_hom_snd v t f
  intro x
  let y := e.inv x
  obtain ⟨L, _, i, hi, z, hz, hEt⟩ := actualEtaleFieldScheme_fieldOpenAt p (g y)
  let : IsOpenImmersion i := hi
  let : Etale (i ≫ p) := hEt
  let j := pullback.fst g i
  let k := pullback.snd g i
  obtain ⟨b, hb, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := i) y z hz.symm
  let hCart := (IsPullback.of_hasPullback g i).paste_horiz (IsPullback.of_hasPullback f a)
  have hn : AtWorstNodal k :=
    atWorstNodal_transport hCart.isoPullback.symm k hCart.isoPullback_inv_snd (H L (i ≫ a))
  have hOver : j ≫ e.hom ≫ r = k ≫ i ≫ p := by
    rw [he, ← Category.assoc, pullback.condition, Category.assoc]
  have hLift : (j ≫ e.hom) b = x := by
    change e.hom (j b) = _
    rw [hb, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  let : IsOpenImmersion (j ≫ e.hom) := inferInstance
  have h : AtWorstNodal ((j ≫ e.hom) ≫ r) := by
    rw [Category.assoc, hOver, ← Category.assoc]
    exact atWorstNodal_comp_etale_field k (i ≫ p) hn
  exact hLift ▸ actualNodalPoint_of_openLift r (j ≫ e.hom) b (h b)

end WP.Geometry.Prestable
