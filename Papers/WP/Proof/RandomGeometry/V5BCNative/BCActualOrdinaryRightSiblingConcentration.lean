import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingGeneration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment

/-! Uniform concentration of the actual right-sibling sum over
original ordinary ancestries up to a fixed generation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Some actual ancestry of depth at most `H` has a right-sibling
sum at least `a` away from its mean times its depth. -/
def actualOrdinaryRightSiblingErrorBelow (H : ℕ) (a : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ p ∈ actualOrdinaryRightSiblingPaths u, p.length ≤ H ∧
      a ≤ |(p.sum : ℝ) - actualOrdinaryRightSiblingMean * (p.length : ℝ)|}

private theorem pathTail_of_centeredMoment (slope : ℝ) (rate : ℝ)
    (hRate : (∫⁻ d, ENNReal.ofReal (Real.exp (rate * ((d : ℝ) -
      actualOrdinaryRightSiblingMean))) ∂actualOrdinaryRightSiblingStepLaw) ≤
        ENNReal.ofReal (Real.exp (slope * |rate|))) (h : ℕ) (a : ℝ) :
    criticalTreeMeasure (Real.pi / 2)
      (actualOrdinaryRightSiblingPathTailSet h rate actualOrdinaryRightSiblingMean a) ≤
        ENNReal.ofReal (Real.exp ((h : ℝ) * (slope * |rate|) - a)) := by
  refine (actualOrdinaryRightSiblingPathTailSet_measure_le ..).trans ?_
  rw [← actualOrdinaryRightSiblingStepLaw_lintegral]
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (slope * |rate|)))^h / ENNReal.ofReal (Real.exp a) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul,
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),← Real.exp_sub]

/-- Uniform two-sided exponential concentration of the actual right-sibling
sums around the original mean times ordinary depth. -/
theorem actualOrdinaryRightSiblingErrorBelow_measure_le (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (r : ℝ) (H : ℕ), 0 ≤ r → (H : ℝ) ≤ K * r →
      criticalTreeMeasure (Real.pi / 2) (actualOrdinaryRightSiblingErrorBelow H (ε * r)) ≤
        ((H + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-(b * r)))) := by
  let slope := ε / (2 * (K + 1))
  have hSlope : 0 < slope := by dsimp [slope]; positivity
  obtain ⟨δ,hδ,hMom⟩ := Metric.eventually_nhds_iff.mp
    (actualOrdinaryRightSiblingStepLaw_centered_exponential_bound slope hSlope)
  let rate := δ / 2
  have hRate : 0 < rate := half_pos hδ
  have hRateBall : |rate| < δ := by rw [abs_of_pos hRate]; exact half_lt_self hδ
  have hMomPos := hMom (y := rate) (by simpa using hRateBall)
  have hMomNeg := hMom (y := -rate) (by simpa using hRateBall)
  refine ⟨rate * ε / 2,by positivity,?_⟩
  intro r H hr hH
  let μ := criticalTreeMeasure (Real.pi / 2)
  let c := actualOrdinaryRightSiblingMean
  let hit (i : Fin (H + 1)) := actualOrdinaryRightSiblingPathTailSet i.val rate c (rate * (ε * r)) ∪
    actualOrdinaryRightSiblingPathTailSet i.val (-rate) c (rate * (ε * r))
  have hIncl : actualOrdinaryRightSiblingErrorBelow H (ε * r) ⊆ ⋃ i, hit i := by
    rintro t ⟨u,rfl,p,hp,hh,ha⟩
    let i : Fin (H + 1) := ⟨p.length,Nat.lt_succ_of_le hh⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    let d := (p.sum : ℝ) - c * (p.length : ℝ)
    change ε * r ≤ |d| at ha
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd] at ha
      exact Or.inl ⟨u,rfl,p,hp,rfl,mul_le_mul_of_nonneg_left ha hRate.le⟩
    · rw [abs_of_neg (lt_of_not_ge hd)] at ha
      refine Or.inr ⟨u,rfl,p,hp,rfl,?_⟩
      change rate * (ε * r) ≤ -rate * d
      simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left ha hRate.le
  have hKRate : K * slope ≤ ε / 2 := by
    dsimp [slope]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K + 1))).2
    nlinarith
  have hBound (i : Fin (H + 1)) : μ (hit i) ≤
      2 * ENNReal.ofReal (Real.exp (-(rate * ε / 2 * r))) := by
    have hi : (i.val : ℝ) ≤ K * r := (by exact_mod_cast Nat.le_of_lt_succ i.isLt :
      (i.val : ℝ) ≤ (H : ℝ)).trans hH
    have hE : (i.val : ℝ) * (slope * rate) - rate * (ε * r) ≤ -(rate * ε / 2 * r) := by
      have h1 := mul_le_mul_of_nonneg_right hi (mul_nonneg hSlope.le hRate.le)
      have h2 := mul_le_mul_of_nonneg_right hKRate (mul_nonneg hRate.le hr)
      nlinarith
    have hP := pathTail_of_centeredMoment slope rate hMomPos i.val (rate * (ε * r))
    have hM := pathTail_of_centeredMoment slope (-rate) hMomNeg i.val (rate * (ε * r))
    rw [abs_of_pos hRate] at hP
    rw [abs_neg,abs_of_pos hRate] at hM
    have hEE := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hE)
    exact (measure_union_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hP.trans hEE) (hM.trans hEE))
  calc
    _ ≤ μ (⋃ i, hit i) := measure_mono hIncl
    _ ≤ ∑' i, μ (hit i) := measure_iUnion_le hit
    _ ≤ ∑' _ : Fin (H + 1), 2 * ENNReal.ofReal (Real.exp (-(rate * ε / 2 * r))) :=
      ENNReal.tsum_le_tsum hBound
    _ = _ := by rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end WP.V5.Brownian.BC.OrdinaryOffspring
