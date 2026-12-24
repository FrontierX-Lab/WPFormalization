import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingConcentration
import Papers.WP.Proof.Local.MarkedSiblingRate

/-! Simultaneously control all depths with a shrinking Chernoff parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private pathTail_of_centeredMoment from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingConcentration

theorem sibling_adaptive (C : ℝ) (hc : 0 < C) (H : ℕ) (a rate : ℝ) (hRate : 0 < rate)
    (hm : ∀ v ∈ ({rate,-rate} : Set ℝ),
      (∫⁻ d, ENNReal.ofReal (Real.exp (v * ((d : ℝ) -
        actualOrdinaryRightSiblingMean))) ∂actualOrdinaryRightSiblingStepLaw) ≤
        ENNReal.ofReal (Real.exp (C * v ^ 2))) :
    criticalTreeMeasure (Real.pi / 2) (actualOrdinaryRightSiblingErrorBelow H a) ≤
      ((H + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal
        (Real.exp ((H:ℝ) * (C * rate ^ 2) - rate * a))) := by
  let slope := C * rate
  have hMomPos := hm rate (by simp)
  have hMomNeg := hm (-rate) (by simp)
  rw [show C * rate ^ 2 = slope * |rate| by rw [abs_of_pos hRate]; unfold slope; ring] at hMomPos
  rw [show C * (-rate) ^ 2 = slope * |-rate| by
    rw [abs_neg,abs_of_pos hRate]; unfold slope; ring] at hMomNeg
  let μ := criticalTreeMeasure (Real.pi / 2)
  let c := actualOrdinaryRightSiblingMean
  let hit (i : Fin (H + 1)) := actualOrdinaryRightSiblingPathTailSet i.val rate c (rate * a) ∪
    actualOrdinaryRightSiblingPathTailSet i.val (-rate) c (rate * a)
  have hIncl : actualOrdinaryRightSiblingErrorBelow H a ⊆ ⋃ i, hit i := by
    rintro t ⟨u,rfl,p,hp,hh,ha⟩
    let i : Fin (H + 1) := ⟨p.length,Nat.lt_succ_of_le hh⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    let d := (p.sum : ℝ) - c * (p.length : ℝ)
    change a ≤ |d| at ha
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd] at ha
      exact Or.inl ⟨u,rfl,p,hp,rfl,mul_le_mul_of_nonneg_left ha hRate.le⟩
    · rw [abs_of_neg (lt_of_not_ge hd)] at ha
      refine Or.inr ⟨u,rfl,p,hp,rfl,?_⟩
      change rate * a ≤ -rate * d
      simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left ha hRate.le
  have hBound (i : Fin (H + 1)) : μ (hit i) ≤
      2 * ENNReal.ofReal (Real.exp ((H:ℝ) * (C * rate ^ 2) - rate * a)) := by
    have hi : (i.val : ℝ) ≤ H := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hE : (i.val : ℝ) * (slope * rate) - rate * a ≤
        (H:ℝ) * (C * rate ^ 2) - rate * a := by
      unfold slope
      rw [mul_assoc C rate rate,← sq]
      gcongr
    have hP := pathTail_of_centeredMoment slope rate hMomPos i.val (rate * a)
    have hM := pathTail_of_centeredMoment slope (-rate) hMomNeg i.val (rate * a)
    rw [abs_of_pos hRate] at hP
    rw [abs_neg,abs_of_pos hRate] at hM
    have hEE := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hE)
    exact (measure_union_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hP.trans hEE) (hM.trans hEE))
  calc
    _ ≤ μ (⋃ i, hit i) := measure_mono hIncl
    _ ≤ ∑' i, μ (hit i) := measure_iUnion_le hit
    _ ≤ ∑' _ : Fin (H + 1),
      2 * ENNReal.ofReal (Real.exp ((H:ℝ) * (C * rate ^ 2) - rate * a)) :=
      ENNReal.tsum_le_tsum hBound
    _ = _ := by rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end WP.V5.Brownian.BC.OrdinaryOffspring
