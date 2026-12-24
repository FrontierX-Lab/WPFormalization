import Papers.WP.Proof.Local.MarkedRankIntegral

/-! Conditional characteristic functions against all bounded word tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem rank_test_vanishes (b : J → ℝ) (x : J → I)
    (z : ℕ → Word → ℂ) (hz : ∀ N w, ‖z N w‖ ≤ 1) :
    Tendsto (fun n : ℕ =>
      (∫ t, z (n+1) (ordinaryMarkedWordReadout t) * rankPhase b x (n+1) t
        ∂ChildLaw.conditionedChild (n+1)) -
      (∫ t, z (n+1) (ordinaryMarkedWordReadout t) * rankTarget b x
        (originalOrdinaryTreeArityPath t) ∂ChildLaw.conditionedChild (n+1)))
      atTop (𝓝 0) := by
  have h := original_ranked_gaussian (normSum b) (fun N _ => rankWeight b N)
    (fun _ w j => index w (x j)) z hz (by
      filter_upwards [eventually_gt_atTop 0] with N hn
      exact fun _ => rankWeight_bound b hn)
  have ht := (h.comp (tendsto_add_atTop_nat 1)).add (kernelDiff_integral b x z hz)
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    (rank_integral_eq b x _ _ (hz _) (Nat.succ_pos n)).symm)

theorem rank_min_lipschitz (x y : I) : LipschitzWith 1 (intervalMin x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  obtain ⟨u,hu,he,h⟩ := min_point x y f
  obtain ⟨v,hv,he',h'⟩ := min_point x y g
  rw [NNReal.coe_one,one_mul,Real.dist_eq,he,he']
  apply abs_sub_le_iff.mpr
  constructor
  · have h₁ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) v
    rw [Real.dist_eq] at h₁
    exact (sub_le_sub (h v hv) le_rfl).trans ((le_abs_self _).trans h₁)
  have h₂ := ContinuousMap.dist_apply_le_dist (f := g) (g := f) u
  rw [Real.dist_eq,dist_comm g f] at h₂
  exact (sub_le_sub (h' u hu) le_rfl).trans ((le_abs_self _).trans h₂)

theorem rankTarget_continuous (b : J → ℝ) (x : J → I) : Continuous (rankTarget b x) := by
  have hm (j k : J) : Continuous (intervalMin (x j) (x k)) :=
    (rank_min_lipschitz _ _).continuous
  unfold rankTarget gaussFactor pathQuad quadratic
  fun_prop

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
