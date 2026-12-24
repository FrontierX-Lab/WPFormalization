import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowLifetimeMatch

/-! Restricted chains give upper bounds on the original full metrics,
including before the roots are known to have matching ball membership. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

private theorem finiteCost_le_windowLabelCost (T a : ℝ) (z : ℝ → ℝ) (u v : Icc 0 T) :
    finiteCost T z u v ≤ windowLabelCost T a z u v := by
  apply ENNReal.ofReal_le_ofReal
  change z u + z v - 2 * max (sInf (z '' uIcc (u : ℝ) v))
    (sInf (z '' (Icc 0 (min (u:ℝ) v) ∪ Icc (max (u:ℝ) v) T))) ≤
    z u + z v - 2 * sInf (z '' windowLabelArc T a u v)
  unfold windowLabelArc
  split
  · linarith [le_max_left (sInf (z '' uIcc (u : ℝ) v))
      (sInf (z '' (Icc 0 (min (u:ℝ) v) ∪ Icc (max (u:ℝ) v) T)))]
  · linarith [le_max_right (sInf (z '' uIcc (u : ℝ) v))
      (sInf (z '' (Icc 0 (min (u:ℝ) v) ∪ Icc (max (u:ℝ) v) T)))]

theorem finiteCode_dist_le_windowChain {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hT : 0 ≤ T) (e z : ℝ → ℝ) (s t : finiteEndWindows T a b) :
    dist (realFiniteCodeProjection T hT e z s) (realFiniteCodeProjection T hT e z t) ≤
      (finiteWindowChainEDistance T a b e z s t).toReal := by
  let f (u : finiteEndWindows T a b) : Icc 0 T :=
    ⟨u.val,finiteEndWindows_subset_duration ha hab hb u.property⟩
  have hBound := chainEDistance_le_of_mapping (R := localFiniteTreeSame T a b e)
    (S := finiteTreeSame T e) (c := fun s t => windowLabelCost T a z s t) (d := finiteCost T z)
    f (fun _ _ h => h) (fun u v => finiteCost_le_windowLabelCost T a z (f u) (f v)) s t
  have hFinite : finiteWindowChainEDistance T a b e z s t ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost (localFiniteTreeSame T a b e)
      (fun s t => windowLabelCost T a z s t) s t).trans_lt ENNReal.ofReal_lt_top)
  have hS : clampedFiniteTime T hT s = f s := clampedFiniteTime_mem T hT (f s)
  have hU : clampedFiniteTime T hT t = f t := clampedFiniteTime_mem T hT (f t)
  change dist (finiteCodeProjection T e z (clampedFiniteTime T hT s))
    (finiteCodeProjection T e z (clampedFiniteTime T hT t)) ≤ _
  rw [hS,hU]
  exact ENNReal.toReal_mono hFinite hBound

theorem planeCode_dist_le_windowChain (T a b : ℝ) (X Z : ℝ → ℝ)
    (s t : planeEndWindows T a b) :
    dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) ≤
      (planeWindowChainEDistance T a b X Z s t).toReal := by
  have hBound := chainEDistance_le_of_mapping (R := localPlaneTreeSame T a b X)
    (S := planeTreeSame X) (c := fun s t => planeCost Z s t) (d := planeCost Z)
    Subtype.val (fun _ _ h => h) (fun _ _ => le_rfl) s t
  have hFinite : planeWindowChainEDistance T a b X Z s t ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost (localPlaneTreeSame T a b X)
      (fun s t => planeCost Z s t) s t).trans_lt ENNReal.ofReal_lt_top)
  exact ENNReal.toReal_mono hFinite hBound

end WP.V5.Brownian.TangentCoding
