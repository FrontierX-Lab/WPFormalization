import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRegularSheet

/-! Oriented disintegration for an almost everywhere regular atlas map. -/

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


def Regular (F : LocalMap (realDiagram S) (realDiagram R)) : Prop :=
  ∀ i, ∀ᵐ x, x ∈ (realDiagram S).chart i → Function.Surjective (fderiv ℝ (F.onChart i) x)

theorem Regular.rows (hr : Regular F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P) :
    local_rows F h u v := by
  classical
  filter_upwards [hr u.target] with x hs
  intro hx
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
  have hp (a : Branches R i v z) : ∃ B : Patch e, BranchAt F h u v B ∧
      ∀ᶠ y in 𝓝 x, B.share y = (v.realWeight (sheetMove R i v hz a (f y))).toNNReal :=
    regular_sheet F h u v h₁ (hs h₁) (branchArrow R i v hz a) rfl rfl
      (by rw [← Arrow.homeo_source]; exact hg.self_of_nhds.1 a)
  choose B hb he using hp
  obtain ⟨b,hb',he'⟩ := Patch.enumerate B
  refine ⟨_,hg.and (eventually_all.mpr he),b,?_,?_⟩
  · intro k
    rcases hb' k with heq|⟨a,heq⟩
    · rw [heq]
      exact fun _ hy => hy.elim
    rw [heq]
    exact hb a
  intro y hy
  have hmass : realMass R i v (f y) =
      ∑ a, v.realWeight (sheetMove R i v hz a (f y)) := by
    rw [hy.1.2.2.2,finsum_eq_sum_of_fintype]
  rw [he' y,tsum_fintype]
  change _ = ENNReal.ofReal (realMass R i v (f y))
  rw [hmass,ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun a _ => by rw [hy.2 a]; rfl
  intro a _
  exact v.nonneg _

theorem Regular.disintegrate (hr : Regular F) (h : e = d + 1)
    (U : FiniteCover P N) (V : FiniteCover Q M) :
    ∃ B : Subdivision e M N, Aligned F U V B h ∧ Oriented B :=
  from_rows (fun _ _ => hr.rows h _ _)
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
