import Papers.WP.Proof.Local.MarkedShortArms

/-! A simultaneous estimate for all pairs at a common interval minimum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def shortOverflow (J N : ℕ) (v : ℝ) : Set FiniteTree :=
  {t | (ordinaryMarkedWordReadout t).length ≤ J * 32 ^ meshDepth N ∧
    ∃ i j, t ∈ shortEvent N i j v}

theorem shortOverflow_tail {K v : ℝ} {N : ℕ} (hK : 0 ≤ K) (hn : 0 < N)
    (J : ℕ) (hv : 0 < v) :
    ChildLaw.conditionedChild N (treeGood K N ∩ shortOverflow J N v) ≤ ENNReal.ofReal
      ((J ^ 2 * pairConstant (shortConstant K) / v^24) * (1/4:ℝ)^meshDepth N) := by
  let F := Finset.range (J * 32 ^ meshDepth N)
  let S := fun e : ℕ × ℕ => treeGood K N ∩ shortEvent N e.1 e.2 v
  refine le_trans (b := ChildLaw.conditionedChild N
    (⋃ e ∈ F ×ˢ F, S e)) (measure_mono ?_) ?_
  · rintro t ⟨ht,hm,i,j,he⟩
    exact mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (he.1.trans_le hm), Finset.mem_range.mpr (he.2.1.trans_le hm)⟩,ht,he⟩
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun e _ =>
    shortEvent_tail hK hn e.1 e.2 hv)).trans ?_)
  rw [Finset.sum_const,Finset.card_product,Finset.card_range,nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [pow_mul, show (1/4:ℝ) = 32 * 32 * (1/2:ℝ)^12 by norm_num,
    mul_pow (32 * 32:ℝ),mul_pow (32:ℝ) 32]
  exact le_of_eq (by ring)

theorem meshDepth_atTop : Tendsto meshDepth atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (32^k)] with N hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem shortOverflow_small {K v δ : ℝ} (hK : 0 ≤ K) (J : ℕ) (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ChildLaw.conditionedChild N (treeGood K N ∩ shortOverflow J N v) ≤
      ENNReal.ofReal δ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
    (by norm_num)).comp meshDepth_atTop
  have h₁ := h.const_mul ((J:ℝ) ^ 2 * pairConstant (shortConstant K) / v^24)
  rw [mul_zero] at h₁
  filter_upwards [eventually_gt_atTop 0,h₁.eventually (gt_mem_nhds hδ)] with N hn he
  exact (shortOverflow_tail hK hn J hv).trans (ENNReal.ofReal_le_ofReal he.le)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
