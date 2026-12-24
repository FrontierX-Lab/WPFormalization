import Papers.WP.Proof.Local.MarkedBlockSize

/-! Adjacent block endpoints form a valid pair of ranks at the prescribed scale. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem block_close {w : Word} {k d e : ℕ} (hw : 32 ^ (k + d) ≤ w.length)
    (he : (e + 1) * 32 ^ d < w.length) :
    closeRanks w k ((e + 1) * 32 ^ d) (e * 32 ^ d) := by
  have h₁ : e * 32 ^ d < w.length :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ e)) he
  have h₂ : 0 < (w.length : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt he
  unfold closeRanks
  rw [rankTime_val _ _ he.le, rankTime_val _ _ h₁.le, ← sub_div,add_mul,one_mul,
    Nat.cast_add,add_sub_cancel_left, Nat.cast_pow,Nat.cast_ofNat, abs_of_nonneg (by positivity),
    div_pow, one_pow, div_le_div_iff₀ h₂ (by positivity), one_mul, mul_comm, ← pow_add]
  exact_mod_cast hw

def rankValue (N : ℕ) (t : FiniteTree) (i : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 4 : ℝ)) * (ordinarySpatialCoordinates t).2.2 i

def edgeEvent (N d e : ℕ) (v : ℝ) : Set FiniteTree :=
  {t | (e + 1) * 32 ^ d < (ordinaryMarkedWordReadout t).length ∧
    v ≤ |rankValue N t ((e + 1) * 32 ^ d) - rankValue N t (e * 32 ^ d)|}

theorem edgeEvent_tail {K Q L : ℝ} {N k d : ℕ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hn : 0 < N) (hd : k + d = meshDepth N) (e : ℕ) {v : ℝ} (hv : 0 < v) :
    ChildLaw.conditionedChild N (validMesh K Q L N ∩ edgeEvent N d e v) ≤
      ENNReal.ofReal (meshConstant K Q L * (1/2:ℝ)^(12*k) / v^24) := by
  have hk : 32 ^ (k + d) ≤ N := hd ▸ Nat.pow_log_le_self 32 hn.ne'
  let G := validMesh K Q L N ∩ {t | (e + 1) * 32 ^ d < (ordinaryMarkedWordReadout t).length}
  have he := pair_estimate hK hL ((Nat.pow_le_pow_right (by decide : 0 < 32)
    (Nat.le_add_right k d)).trans hk) (fun _ => (e + 1) * 32 ^ d) (fun _ => e * 32 ^ d)
    (G := G) (fun _ ht => ht.1.1) (fun t ht => ⟨ht.2,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ e)) ht.2,
      block_close (hk.trans ht.1.2) ht.2⟩) v hv
  refine le_trans (measure_mono ?_) he
  rintro t ⟨ht,hi,hj⟩
  refine ⟨⟨ht,hi⟩,?_⟩
  simpa only [rankValue, ← mul_sub, rankGap, Set.mem_ofPred_eq] using hj

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
