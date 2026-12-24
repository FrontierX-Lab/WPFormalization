import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreActiveSlice

/-! Every supported comparison over a regular point has one active vertical parameter. -/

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



namespace Blocks
variable {u : Cutoff Q} {v : Cutoff P} (A : Blocks F h u v)

theorem parameter {x : RealModel d} (i : A.Item) {y : RealModel e}
    (hp : (A.part i).share y ≠ 0) (ha : (A.location i y).1 = complexify d x) :
    ∃! w, w ∈ A.active x i ∧ A.slice x i w = y := by
  obtain ⟨z,hz,hzy⟩ := (A.part i).supported (show y ∈ Function.support _ from hp)
  have ht := (A.labelled i z hz).2.2.2.eq_of_nhds
  rw [hzy] at ht
  rw [location,SheetKey.first,ht] at ha
  have he := (complexify d).injective ha
  obtain ⟨⟨r,w⟩,rfl⟩ := (coordinates_bijective h).2 z
  rw [projection_coordinates] at he
  change r = x at he
  subst r
  have hm : w ∈ A.active x i := ⟨hz,by rw [slice,hzy]; exact hp⟩
  exact ⟨w,⟨hm,hzy⟩,fun _ hb => A.slice_injective x i hb.1 hm (hb.2.trans hzy.symm)⟩

theorem identified {x : RealModel d} {y : RealModel e}
    (hy : y ∈ Function.support u.realWeight)
    (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) y))
    (b : Values R (F.onIndex u.target) v.target)
    (hb : b ∈ Fibre R (F.onIndex u.target) v.target (complexify d (F.onChart u.target y))
      v.support) (hw : v.weight b.1 ≠ 0) (ht : b.1 = complexify d x) :
    ∃! t : A.Item × RealModel 1, t.2 ∈ A.active x t.1 ∧
      A.slice x t.1 t.2 = y ∧ A.location t.1 y = b := by
  obtain ⟨i,⟨hp,hq⟩,hi⟩ := A.unique_lift hy hs b hb hw
  obtain ⟨w,⟨hm,hf⟩,hu⟩ := A.parameter i hp (by rw [hq,ht])
  refine ⟨(i,w),⟨hm,hf,hq⟩,?_⟩
  rintro ⟨j,s⟩ ⟨hj,he,hb'⟩
  change A.slice x j s = y at he
  have hp' : (A.part j).share y ≠ 0 := by rw [← he]; exact hj.2
  have hij : j = i := hi j ⟨hp',hb'⟩
  subst j
  exact Prod.ext rfl (hu s ⟨hj,he⟩)

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
