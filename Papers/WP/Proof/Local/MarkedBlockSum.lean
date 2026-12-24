import Papers.WP.Proof.Local.MarkedBlockLevel

/-! Sum the probability bounds over all levels of the actual preorder mesh. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem block_sum_le (n : ℕ) : ∑ k ∈ Finset.range n, (1/2:ℝ)^k ≤ 2 := by
  suffices h : ∑ k ∈ Finset.range n, (1/2:ℝ)^k + 2 * (1/2:ℝ)^n = 2 by
    exact (le_add_of_nonneg_right (by positivity)).trans h.le
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

def chainEvent (N : ℕ) (A : ℝ) : Set FiniteTree :=
  {t | blockChain (rankValue N t) (ordinaryMarkedWordReadout t).length (meshDepth N) A}

theorem chainEvent_tail {K Q L A : ℝ} {N : ℕ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hn : 0 < N) (ha : 0 < A) :
    ChildLaw.conditionedChild N (validMesh K Q L N ∩ (chainEvent N A)ᶜ) ≤
    ENNReal.ofReal (blockCount Q * meshConstant K Q L / A^24 * 2) := by
  let S := fun k => validMesh K Q L N ∩ {t | ¬ blockStep (rankValue N t)
    (ordinaryMarkedWordReadout t).length (meshDepth N - k) (A * (9/10:ℝ)^k)}
  refine le_trans (b := ChildLaw.conditionedChild N
    (⋃ k ∈ Finset.range (meshDepth N + 1), S k)) (measure_mono ?_) ?_
  · rintro t ⟨ht,hh⟩
    by_contra hbad
    apply hh
    intro k d hd
    have hsub : meshDepth N - k = d := by omega
    intro e he
    exact le_of_not_gt fun hg => hbad (mem_iUnion₂.mpr
      ⟨k,Finset.mem_range.mpr (by omega),ht,by rw [hsub]; exact fun h => hg.not_ge (h e he)⟩)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun k
    (hk : k ∈ Finset.range (meshDepth N + 1)) => level_tail (Q := Q) hK hL hn
      (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ha)).trans ?_)
  have hc : 0 < meshConstant K Q L := pairConstant_pos _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (block_sum_le _) (by positivity))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
