import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftedLeafDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftedInfiniteLeaves
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Chain

/-! The proof of the untrimmed GH obstruction on the actual infinite graft.
The radius and separation estimates are for its original ambient metric. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace WP.V5.Brownian.BC.RootForestGeometry

open Common VertexRoot WP.V5.Brownian.BC.Geometry DecorationPath

private def leafDepthPoint (t : ℝ) : Triangle := triangleSide 2 (-t)

private theorem leafDepthPoint_im (t : ℝ) : (leafDepthPoint t).val.im = Real.exp t := by
  norm_num [leafDepthPoint,triangleSide,sidePoint]

private theorem leafDepthPoint_distance_to_entrance (t : ℝ) (ht : 0 ≤ t) :
    dist (leafDepthPoint t).val (leafDepthPoint 0).val = t := by
  rw [UpperHalfPlane.dist_of_re_eq (show (leafDepthPoint t).val.re = (leafDepthPoint 0).val.re from rfl),
    leafDepthPoint_im,leafDepthPoint_im,Real.log_exp,Real.log_exp,Real.dist_eq,sub_zero,abs_of_nonneg ht]

/-- For each fixed number of actual real leaf cusps, their high points at
physical depth `L/2` give the original `L`-separated packing in `B_(3L/4)`. -/
theorem actual_graft_untrimmed_leaf_packing (d : InfiniteStarSeed)
    (G : GraftMetricRegularity (infiniteGraftedData d)) (K : ℕ) :
    let g := infiniteGraftedData d
    let o := graftedAreaRoot g G
    ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4*a ≤ L →
      ∃ x : Fin K → GraftedSurface g G,
        (∀ i, dist (x i) o ≤ 3*L/4) ∧ (∀ i j, i ≠ j → L ≤ dist (x i) (x j)) := by
  classical
  let g := infiniteGraftedData d
  let o := graftedAreaRoot g G
  let A := {v : GraftVertex g // graftLeaf g v}
  let : Infinite A := actual_infinite_graft_has_infinite_leaves d
  let f (i : Fin K) : A := Infinite.natEmbedding A i.val
  have hf : Function.Injective f := (Infinite.natEmbedding A).injective.comp Fin.val_injective
  let e (i : Fin K) := graftPiece g G (f i).val (leafDepthPoint 0)
  let a := ∑ i : Fin K, dist (e i) o
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  refine ⟨a,ha,?_⟩
  intro L hL hLarge
  let x (i : Fin K) := graftPiece g G (f i).val (leafDepthPoint (L/2))
  refine ⟨x,?_,?_⟩
  · intro i
    have hBase : dist (e i) o ≤ a := Finset.single_le_sum
      (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    have hDepth : dist (x i) (e i) ≤ L/2 := by
      calc
        _ ≤ dist (leafDepthPoint (L/2)).val (leafDepthPoint 0).val :=
          piece_dist_le g G _ _ _
        _ = _ := leafDepthPoint_distance_to_entrance _ (by positivity)
    linarith only [dist_triangle (x i) (e i) o,hDepth,hBase,hLarge]
  · intro i j hij
    have hv : (f i).val ≠ (f j).val := fun he => hij (hf (Subtype.ext he))
    have hHeight : 1 ≤ (leafDepthPoint (L/2)).val.im := by
      rw [leafDepthPoint_im]
      exact Real.one_le_exp (by positivity)
    have h := actual_grafted_distinct_leaf_depth_sum_le_distance g G (f i).val (f j).val
      (f i).property (f j).property hv (leafDepthPoint (L/2)) (leafDepthPoint (L/2)) hHeight hHeight
    rw [leafDepthPoint_im,Real.log_exp] at h
    linarith only [h]

end WP.V5.Brownian.BC.RootForestGeometry
