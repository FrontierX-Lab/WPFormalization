import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreLabelledPatch

/-! A finite family representing every branch above a neighbourhood of a regular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



variable (F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P)

theorem has_packet {x : RealModel e} (hx : x ∈ Function.support u.realWeight)
    (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) x)) :
    ∃ A : Packet F h u v, ∀ᶠ y in 𝓝 x, A.Valid y := by
  classical
  let i := F.onIndex u.target
  let f := F.onChart u.target
  let z := complexify d (f x)
  have h₁ : x ∈ (realDiagram S).chart u.target := u.inside (u.supportReal hx)
  have hz : z ∈ (P i).coordinates.domain := F.mapsChart u.target h₁
  let _ : Finite (Branches R i v z) := fibre_finite R hz v.compact v.inside
  let _ := Fintype.ofFinite (Branches R i v z)
  have ht : ContinuousAt f x :=
    ((F.smooth _).contDiffAt (((realDiagram S).chartOpen _).mem_nhds h₁)).continuousAt
  have hg : ∀ᶠ y in 𝓝 x, GoodAt R i v hz (f y) := ht.eventually (good_near R i v hz)
  let a : Branches R i v z → SheetKey R i v := fun b => ⟨z,hz,b⟩
  have hp (b : Branches R i v z) : ∃ B : Patch e, follows F h u v (a b) B ∧
      ∀ᶠ y in 𝓝 x, B.share y = (v.realWeight ((a b).move (f y))).toNNReal :=
    patch_for_key F h u v h₁ hs (a b) (hg.self_of_nhds.1 b)
  choose B hb he using hp
  refine ⟨⟨_,inferInstance,a,B,hb⟩,?_⟩
  filter_upwards [hg,eventually_all.mpr he] with y hy hy'
  refine ⟨hy.1,hy.2.1,hy.2.2.1,hy',?_⟩
  change (∑' b, ((B b).share y : ℝ≥0∞)) = ENNReal.ofReal (realMass R i v (f y))
  rw [tsum_fintype,hy.2.2.2,finsum_eq_sum_of_fintype,ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun b _ => by rw [hy' b]; rfl
  intro b _
  exact v.nonneg _

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
