import Papers.WP.Proof.Local.MarkedBlockRanks

/-! A union bound at each integer scale, with constants independent of the leaf count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem block_rate {A C : ℝ} (ha : 0 < A) (hc : 0 ≤ C) (J k : ℕ) :
    ((J * 32 ^ k : ℕ) : ℝ) * (C * (1/2:ℝ)^(12*k) / (A * (9/10:ℝ)^k)^24) ≤
    (J * C / A^24) * (1/2:ℝ)^k := by
  have hh : (32:ℝ) * (1/2)^12 / (9/10)^24 ≤ 1/2 := by norm_num
  have he := pow_le_pow_left₀ (by positivity) hh k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (J:ℝ) * C / A^24 by positivity))
  push_cast
  rw [pow_mul,div_pow (32 * (1/2:ℝ)^12) _ k, mul_pow (32:ℝ) _ k,
    mul_pow A, ← pow_mul (9/10:ℝ) k, mul_comm k 24, pow_mul]
  exact le_of_eq (by ring)

theorem level_tail {K Q L A : ℝ} {N k d : ℕ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hn : 0 < N) (hd : k + d = meshDepth N) (ha : 0 < A) :
    ChildLaw.conditionedChild N
      (validMesh K Q L N ∩ {t | ¬ blockStep (rankValue N t)
        (ordinaryMarkedWordReadout t).length d (A * (9/10:ℝ)^k)}) ≤
    ENNReal.ofReal ((blockCount Q * meshConstant K Q L / A^24) * (1/2:ℝ)^k) := by
  let S := fun e => validMesh K Q L N ∩ edgeEvent N d e (A * (9/10:ℝ)^k)
  refine le_trans (b := ChildLaw.conditionedChild N
    (⋃ e ∈ Finset.range (blockCount Q * 32 ^ k), S e)) (measure_mono ?_) ?_
  · rintro t ⟨ht,hh⟩
    by_contra hbad
    apply hh
    intro e he
    exact le_of_not_gt fun hg => hbad (mem_iUnion₂.mpr
      ⟨e,Finset.mem_range.mpr (block_index_lt ht hd he),ht,he,hg.le⟩)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun e _ =>
    edgeEvent_tail (Q := Q) hK hL hn hd e (show 0 < A * (9/10:ℝ)^k by positivity))).trans ?_)
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (block_rate ha (pairConstant_pos _).le _ _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
