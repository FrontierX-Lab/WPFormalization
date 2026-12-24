import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueNormal
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath

/-! Different actual leaf triangles have disjoint high cusp pieces in the
literal folded graft. The clipped height is tested against every chain. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.RootForestGeometry

open Common VertexRoot RootForestEdges WP.V5.Brownian.BC.Geometry FirstCut

private theorem no_step_of_leaf_angles (c : Code) (b : Bool) (s : TraceState)
    (h : nodeAngles c s = none) : nextState c b s = none := by
  cases s with
  | finite t => cases t <;> simp_all [nodeAngles,nextState]
  | spine k => cases c <;> simp_all [nodeAngles,nextState]

private theorem paired_leaf_side_zero (c : Code) (v w : Vertex c) (j k : Fin 3)
    (hv : IsLeaf c v) (hp : Paired c v j w k) : j = 0 := by
  rcases hp with hp | hp
  · rcases hp.2 with ⟨p,hp,hroot | ⟨q,b,rfl,hq,_⟩⟩
    · exact hroot.2.2
    · have hvalid := w.property
      rw [hp] at hvalid
      change (trace c (q ++ [b])).isSome at hvalid
      rw [trace_append_one] at hvalid
      unfold IsLeaf vertexAngles at hv
      rw [hq] at hv
      cases ht : trace c q with
      | none => simp [ht] at hvalid
      | some s =>
        have hLeaf : nodeAngles c s.1 = none := by simpa [ht] using hv
        simp [ht,no_step_of_leaf_angles c b s.1 hLeaf] at hvalid
  · exact hp.1

private theorem graft_paired_leaf_side_zero (g : GraftedData) (v w : GraftVertex g)
    (j k : Fin 3) (hv : graftLeaf g v) (hp : graftPaired g v j w k) : j = 0 := by
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,_,hp⟩ | ⟨p,i,rfl,rfl,hj,_⟩
  · exact paired_leaf_side_zero _ _ _ _ _ hv hp
  · exact paired_leaf_side_zero _ _ _ _ _ hv hp
  · exact paired_leaf_side_zero _ _ _ _ _ hv hp
  · exact hj

private theorem side_zero_below_unit (t : ℝ) : (triangleSide 0 t).val.im ≤ 1 := by
  have h : Real.exp (2 * t) = (Real.exp t)^2 := by rw [two_mul,Real.exp_add,pow_two]
  change (sidePoint 0 t).im ≤ 1
  rw [show (sidePoint 0 t).im = Real.exp t / (1 + Real.exp (2*t)) by simp [sidePoint],h]
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg (Real.exp t - 1)]

private def clippedLeafHeight (z : ℍ) : ℝ := max 0 (Real.log z.im)

private theorem clippedLeafHeight_lipschitz : LipschitzWith 1 clippedLeafHeight := by
  have h : LipschitzWith 1 (fun z : ℍ => Real.log z.im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using UpperHalfPlane.dist_log_im_le x y
  exact h.const_max 0

private def weightedLeafDepth (g : GraftedData) (a : GraftVertex g → ℝ)
    (x : GraftRawPoint g) : ℝ := a x.1 * clippedLeafHeight x.2.val

private theorem weighted_leaf_depth_zero_on_paired_side (g : GraftedData)
    (a : GraftVertex g → ℝ) (ha : ∀ v, a v ≠ 0 → graftLeaf g v)
    (w u : GraftVertex g) (j k : Fin 3) (s : ℝ) (hp : graftPaired g w j u k) :
    weightedLeafDepth g a (w,triangleSide j s) = 0 := by
  by_cases h : a w = 0
  · simp [weightedLeafDepth,h]
  · have hj := graft_paired_leaf_side_zero g w u j k (ha w h) hp
    subst j
    simp [weightedLeafDepth,clippedLeafHeight,Real.log_nonpos (triangleSide 0 s).val.im_pos.le
      (side_zero_below_unit s)]

private theorem weighted_leaf_depth_equal_on_fold (g : GraftedData)
    (a : GraftVertex g → ℝ) (x y : GraftRawPoint g) (h : graftFoldGlue g x y) :
    weightedLeafDepth g a x = weightedLeafDepth g a y := by
  obtain ⟨w,s,_,rfl,rfl⟩ := h
  have he : (triangleSide 1 s).val.im = (triangleSide 2 (-s)).val.im := by
    norm_num [triangleSide,sidePoint]
  simp [weightedLeafDepth,clippedLeafHeight,he]

private theorem edist_weighted_leaf_depth_le_link (g : GraftedData)
    (a : GraftVertex g → ℝ) (ha : ∀ v, a v ≠ 0 → graftLeaf g v)
    (haBound : ∀ v, |a v| ≤ 1) (x y : GraftRawPoint g) :
    edist (weightedLeafDepth g a x) (weightedLeafDepth g a y) ≤ graftedLinkCost g x y := by
  classical
  unfold graftedLinkCost
  split_ifs with hGlue hVertex
  · have hEqual : weightedLeafDepth g a x = weightedLeafDepth g a y := by
      rcases (symmetric_graft_glue_iff g x y).mp hGlue with h | h | h
      · obtain ⟨w,u,j,k,s,hp,rfl,rfl⟩ := h
        rw [weighted_leaf_depth_zero_on_paired_side g a ha w u j k s hp,
          weighted_leaf_depth_zero_on_paired_side g a ha u w k j _ (graftPaired_symm g w u j k hp)]
      · exact weighted_leaf_depth_equal_on_fold g a x y h
      · exact (weighted_leaf_depth_equal_on_fold g a y x h).symm
    simp [hEqual]
  · simp only [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hLip := clippedLeafHeight_lipschitz.dist_le_mul x.2.val y.2.val
    simp only [NNReal.coe_one,one_mul] at hLip
    change dist (a x.1 * clippedLeafHeight x.2.val) (a y.1 * clippedLeafHeight y.2.val) ≤ _
    rw [←hVertex,Real.dist_eq,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (haBound x.1)).trans hLip
  · exact le_top

private theorem edist_real_endpoints_le_fin_sum (n : ℕ) (f : Fin (n+1) → ℝ) :
    edist (f 0) (f (Fin.last n)) ≤ ∑ i : Fin n, edist (f i.castSucc) (f i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    apply (edist_triangle _ (f (Fin.succ 0)) _).trans
    apply add_le_add
    · rfl
    · simpa only [Fin.succ_last,Fin.succ_castSucc] using ih (fun i => f i.succ)

private theorem edist_weighted_leaf_depth_le_chain (g : GraftedData)
    (a : GraftVertex g → ℝ) (ha : ∀ v, a v ≠ 0 → graftLeaf g v)
    (haBound : ∀ v, |a v| ≤ 1) (x y : GraftRawPoint g) :
    edist (weightedLeafDepth g a x) (weightedLeafDepth g a y) ≤ graftedChainEDistance g x y := by
  classical
  unfold graftedChainEDistance
  refine le_iInf fun n => le_iInf fun q => ?_
  split_ifs with h
  · rw [←h.1,←h.2]
    exact (edist_real_endpoints_le_fin_sum n (weightedLeafDepth g a ∘ q)).trans
      (Finset.sum_le_sum fun i _ => edist_weighted_leaf_depth_le_link g a ha haBound
        (q i.castSucc) (q i.succ))
  · exact le_top

/-- Two separate original leaves force every actual chain between
high points to pay the sum of their logarithmic cusp depths. -/
theorem actual_grafted_distinct_leaf_depth_sum_le_distance
    (g : GraftedData) (G : GraftMetricRegularity g) (v w : GraftVertex g)
    (hv : graftLeaf g v) (hw : graftLeaf g w) (hvw : v ≠ w)
    (x y : Triangle) (hx : 1 ≤ x.val.im) (hy : 1 ≤ y.val.im) :
    Real.log x.val.im + Real.log y.val.im ≤ dist (graftPiece g G v x) (graftPiece g G w y) := by
  classical
  let a (u : GraftVertex g) : ℝ := if u = v then 1 else if u = w then -1 else 0
  have ha (u : GraftVertex g) (h : a u ≠ 0) : graftLeaf g u := by
    by_cases hV : u = v
    · rwa [hV]
    by_cases hW : u = w
    · rwa [hW]
    · exact False.elim (h (by simp [a,hV,hW]))
  have hBound (u : GraftVertex g) : |a u| ≤ 1 := by
    unfold a
    split_ifs <;> norm_num
  have h := edist_weighted_leaf_depth_le_chain g a ha hBound (v,x) (w,y)
  have hx' : 0 ≤ Real.log x.val.im := Real.log_nonneg hx
  have hy' : 0 ≤ Real.log y.val.im := Real.log_nonneg hy
  have hsum := add_nonneg hx' hy'
  have he : edist (weightedLeafDepth g a (v,x)) (weightedLeafDepth g a (w,y)) =
      ENNReal.ofReal (Real.log x.val.im + Real.log y.val.im) := by
    rw [edist_dist]
    simp [weightedLeafDepth,a,hvw.symm,clippedLeafHeight,max_eq_right hx',max_eq_right hy',
      Real.dist_eq,sub_neg_eq_add,abs_of_nonneg hsum]
  rw [he] at h
  change Real.log x.val.im + Real.log y.val.im ≤ (graftedChainEDistance g (v,x) (w,y)).toReal
  simpa only [ENNReal.toReal_ofReal hsum] using ENNReal.toReal_mono (G.finite _ _) h

end WP.V5.Brownian.BC.RootForestGeometry
