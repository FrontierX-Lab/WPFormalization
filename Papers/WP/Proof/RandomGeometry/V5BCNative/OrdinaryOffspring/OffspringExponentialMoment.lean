import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackPatchAngularVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.ZeroOffspringWeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellCatalanBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Small exponential moments of the literal ordinary offspring weights.
The Catalan count and the actual black-patch angular bound leave a
geometric ratio less than one at the original critical value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

theorem ordinaryQ_mul_pi_sq_lt_three_halves : ordinaryQ * Real.pi ^ 2 < 3 / 2 := by
  have hθ : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
  have hb : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨hθ.le, by linarith [Real.pi_pos]⟩
  have ha := WP.V5.BC.criticalArgument _ hb
  have hXR := WP.XR_le_self_interval _ ⟨ha.1, ha.2.trans (by linarith [WP.y₀_lt_three_halves])⟩
  have hQ : ordinaryQ ≤ WP.V5.BC.criticalZ := by
    rw [ordinaryQ, ← legacy_F, WP.V5.BC.criticalF_eq_XR_div _ hθ.ne']
    exact (div_le_iff₀ (sq_pos_of_pos hθ)).2 (by simpa [mul_comm] using hXR)
  calc
    ordinaryQ * Real.pi ^ 2 ≤ WP.V5.BC.criticalZ * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    _ = WP.y₀ := by rw [WP.V5.BC.criticalZ, div_mul_cancel₀ _ (pow_ne_zero _ Real.pi_ne_zero)]
    _ < _ := WP.y₀_lt_three_halves

private theorem rawBlobCoefficient_fixed_nodes_le (ε K n : ℕ) (hn : K + ε = n + 2) :
    rawBlobCoefficient ε K ≤ (4 : ℝ≥0∞)^n *
      ((n : ℝ≥0∞) + 3) * (6 * (n : ℝ≥0∞) + 1) * obtuseAngleArea^n := by
  classical
  let f (s : Shape) (r : Option (LeafIndex s)) : ℝ≥0∞ :=
    let p : PatchShape := ⟨s,r⟩
    if blackPorts p = K ∧ redBit p = ε ∧ ¬RootPortRed p then patchAngularVolume p else 0
  have hnOf (s : Shape) (r : Option (LeafIndex s))
      (hK : blackPorts ⟨s,r⟩ = K) (hε : redBit ⟨s,r⟩ = ε) : s.numNodes = n := by
    have h := (cutRoot_size_dictionary ⟨s,r⟩ K hK).2.2
    rw [hε,hn] at h
    simpa using (Nat.add_right_cancel h)
  have hTsum :
      rawBlobCoefficient ε K = ∑' s : Shape, ∑' r : Option (LeafIndex s), f s r := by
    rw [rawBlobCoefficient_eq_native]
    exact (patchShapeEquiv.symm.tsum_eq _).symm.trans (ENNReal.tsum_sigma f)
  have hPerShape (s : Shape) (hs : s.numNodes = n) :
      (∑' r : Option (LeafIndex s), f s r) ≤
        ((n : ℝ≥0∞) + 3) * ((6 * (n : ℝ≥0∞) + 1) * obtuseAngleArea^n) := by
    have hCard : Fintype.card (Option (LeafIndex s)) = n + 3 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, leafIndex_card,
        BinaryTree.numLeaves_eq_numNodes_succ, hs]
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _r : Option (LeafIndex s), (6 * (n : ℝ≥0∞) + 1) * obtuseAngleArea^n := by
        apply Finset.sum_le_sum
        intro r _
        dsimp only [f]
        split_ifs with hr
        · simpa only [hs,obtuseAngleArea] using (blackPatch_angular_volume_bound ⟨s,r⟩ hr.2.2)
        · exact zero_le
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,Nat.cast_add,Nat.cast_ofNat]
  rw [hTsum,tsum_eq_sum (s:=BinaryTree.treesOfNumNodesEq n)]
  · calc
      _ ≤ ∑ s ∈ BinaryTree.treesOfNumNodesEq n,
          ((n : ℝ≥0∞) + 3) * ((6 * (n : ℝ≥0∞) + 1) * obtuseAngleArea^n) := by
        apply Finset.sum_le_sum
        intro s hs
        exact hPerShape s (BinaryTree.mem_treesOfNumNodesEq.mp hs)
      _ = (catalan n : ℝ≥0∞) * (((n : ℝ≥0∞) + 3) *
          ((6 * (n : ℝ≥0∞) + 1) * obtuseAngleArea^n)) := by
        simp only [Finset.sum_const,nsmul_eq_mul,BinaryTree.treesOfNumNodesEq_card_eq_catalan]
      _ ≤ _ := by
        have h : (catalan n : ℝ≥0∞) ≤ (4 : ℝ≥0∞)^n := by
          exact_mod_cast CoefficientRoot.catalan_le_four_power n
        simp only [mul_assoc]
        gcongr
  · intro s hs
    apply ENNReal.tsum_eq_zero.mpr
    intro r
    dsimp only [f]
    split_ifs with h
    · exact (hs (BinaryTree.mem_treesOfNumNodesEq.mpr (hnOf s r h.1 h.2.1))).elim
    · rfl

private def angleDecayRatio : ℝ := ordinaryQ * Real.pi ^ 2 / 2

private theorem angleDecayRatio_le : angleDecayRatio ≤ 3 / 4 := by
  unfold angleDecayRatio
  linarith [ordinaryQ_mul_pi_sq_lt_three_halves]

private theorem angleDecayRatio_to_ENNReal :
    ENNReal.ofReal angleDecayRatio = ENNReal.ofReal ordinaryQ * (4 * obtuseAngleArea) := by
  have hQ : 0 ≤ ordinaryQ := NativeQ.ordinaryQ_pos.le
  have h : (4 : ℝ≥0∞) * obtuseAngleArea = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [obtuseAngleArea,show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h, ← ENNReal.ofReal_mul hQ]
  congr 1
  unfold angleDecayRatio
  ring

private theorem positive_offspring_weight_bound (k : ℕ) :
    rawOffspringWeight (k + 1) ≤
      (1 + ENNReal.ofReal xiCrit * (4 * obtuseAngleArea)) *
        (((k : ℝ≥0∞) + 4) * (6 * ((k : ℝ≥0∞) + 1) + 1)) *
        ENNReal.ofReal angleDecayRatio^k := by
  let A := obtuseAngleArea
  let ξ := ENNReal.ofReal xiCrit
  let q := ENNReal.ofReal ordinaryQ
  let P := ((k : ℝ≥0∞) + 4) * (6 * ((k : ℝ≥0∞) + 1) + 1)
  have hQ : 0 ≤ ordinaryQ := NativeQ.ordinaryQ_pos.le
  have hNoRed :
      rawBlobCoefficient 0 (k+2) ≤ P * (4*A)^k := by
    apply (rawBlobCoefficient_fixed_nodes_le 0 (k+2) k (Nat.add_zero _)).trans
    have h0 : ((k : ℝ≥0∞) + 3) * (6 * (k : ℝ≥0∞) + 1) ≤ P := by
      dsimp only [P]
      gcongr <;> norm_num
    rw [mul_pow]
    calc
      _ = (((k : ℝ≥0∞) + 3) * (6 * (k : ℝ≥0∞) + 1)) * (4^k*A^k) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right h0 zero_le
  have hRed :
      rawBlobCoefficient 1 (k+2) ≤ P * (4*A)^(k+1) := by
    apply (rawBlobCoefficient_fixed_nodes_le 1 (k+2) (k+1) (by omega)).trans_eq
    rw [mul_pow,Nat.cast_add,Nat.cast_one]
    have hC : (k : ℝ≥0∞) + 1 + 3 = (k : ℝ≥0∞) + 4 := by ring
    rw [hC]
    dsimp only [P]
    ac_rfl
  have hpow : ENNReal.ofReal (ordinaryQ ^ (((k+2:ℕ):ℤ)-2)) = q^k := by
    have hi : (((k+2:ℕ):ℤ)-2) = (k:ℤ) := by omega
    rw [hi,zpow_natCast,ENNReal.ofReal_pow hQ]
  change (rawBlobCoefficient 0 (k+2)+ξ*rawBlobCoefficient 1 (k+2)) *
    ENNReal.ofReal (ordinaryQ ^ (((k+2:ℕ):ℤ)-2)) ≤ _
  rw [hpow,angleDecayRatio_to_ENNReal]
  calc
    _ ≤ (P*(4*A)^k+ξ*(P*(4*A)^(k+1)))*q^k := by gcongr
    _ = (1+ξ*(4*A))*P*(q*(4*A))^k := by
      rw [pow_succ,mul_pow]
      ring

/-- The exponential moment of the literal original BC coefficients
follows from the one-obtuse-angle constraint at each original cubic vertex. -/
theorem original_offspring_exponential_moment :
    ∃ δ : ℝ, 0 < δ ∧
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ*(k:ℝ))) * rawOffspringWeight k) ≠ ∞ := by
  let δ : ℝ := Real.log (5/4)
  let c : ℝ≥0∞ := 1 + ENNReal.ofReal xiCrit * (4 * obtuseAngleArea)
  let b : ℝ≥0∞ := ENNReal.ofReal (5/4)
  let P (k : ℕ) : ℝ := ((k:ℝ)+4)*(6*((k:ℝ)+1)+1)
  let g (k : ℕ) : ℝ := P k * (15/16:ℝ)^k
  have hδ : 0 < δ := Real.log_pos (by norm_num)
  refine ⟨δ,hδ,?_⟩
  have hc : c ≠ ∞ := by
    unfold c obtuseAngleArea
    finiteness
  have hb : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hpow (k : ℕ) : ENNReal.ofReal (Real.exp (δ * ((k+1:ℕ):ℝ))) = b * b^k := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add, mul_comm δ (k:ℝ),
      Real.exp_nat_mul]
    dsimp only [δ,b]
    rw [Real.exp_log (by norm_num : 0 < (5/4:ℝ)),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num)]
    exact mul_comm _ _
  have hRatio : b * ENNReal.ofReal angleDecayRatio ≤ ENNReal.ofReal (15/16) := by
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5/4:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    linarith [angleDecayRatio_le]
  have hP (k : ℕ) : ((k:ℝ≥0∞)+4)*(6*((k:ℝ≥0∞)+1)+1) = ENNReal.ofReal (P k) := by
    unfold P
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (k:ℝ)+4),
      ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num : 0 ≤ (4:ℝ)),
      ENNReal.ofReal_add (by positivity : 0 ≤ 6*((k:ℝ)+1)) (by norm_num : 0 ≤ (1:ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (6:ℝ)),
      ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num : 0 ≤ (1:ℝ)),
      ENNReal.ofReal_natCast, show ENNReal.ofReal (4:ℝ) = 4 by norm_num,
      show ENNReal.ofReal (6:ℝ) = 6 by norm_num, ENNReal.ofReal_one]
  have hNorm : ‖(15/16 : ℝ)‖ < 1 := by norm_num
  have hg : Summable g := by
    have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 hNorm).mul_left (6:ℝ)
    have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hNorm).mul_left (31:ℝ)
    have h₀ := (summable_pow_mul_geometric_of_norm_lt_one 0 hNorm).mul_left (28:ℝ)
    convert h₂.add (h₁.add h₀) using 1
    funext k
    dsimp [g,P]
    ring
  have hSumG : (∑' k : ℕ, ENNReal.ofReal (g k)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [g,P]; positivity) hg]
    exact ENNReal.ofReal_ne_top
  have hMain (k : ℕ) :
      ENNReal.ofReal (Real.exp (δ*((k+1:ℕ):ℝ))) * rawOffspringWeight (k+1) ≤
        (b*c) * ENNReal.ofReal (g k) := by
    rw [hpow]
    calc
      _ ≤ (b*b^k) * (c*(((k:ℝ≥0∞)+4)*(6*((k:ℝ≥0∞)+1)+1)) *
          ENNReal.ofReal angleDecayRatio^k) :=
        mul_le_mul_of_nonneg_left (positive_offspring_weight_bound k) zero_le
      _ = (b*c) * ENNReal.ofReal (P k) * (b * ENNReal.ofReal angleDecayRatio)^k := by
        rw [hP,mul_pow]
        ac_rfl
      _ ≤ (b*c) * ENNReal.ofReal (P k) * (ENNReal.ofReal (15/16))^k := by gcongr
      _ = (b*c) * ENNReal.ofReal (g k) := by
        have hNonneg : 0 ≤ P k := by dsimp only [P]; positivity
        have hOfReal : ENNReal.ofReal (g k) =
            ENNReal.ofReal (P k) * (ENNReal.ofReal (15/16)) ^ k := by
          calc
            _ = ENNReal.ofReal (P k) * ENNReal.ofReal ((15/16:ℝ)^k) :=
              ENNReal.ofReal_mul hNonneg
            _ = _ := by rw [ENNReal.ofReal_pow (by norm_num)]
        rw [hOfReal,mul_assoc]
  rw [tsum_eq_zero_add' ENNReal.summable,original_zero_offspring_weight]
  apply ENNReal.add_ne_top.mpr
  constructor
  · finiteness
  · apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb hc) hSumG)
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hMain

end WP.V5.Brownian.BC.OrdinaryOffspring
