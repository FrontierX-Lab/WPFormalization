import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingGeneration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment

/-! Uniform linear lower estimates for the right-sibling sums on every
actual ordinary branch segment under the genuine critical angular law. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev μ := criticalTreeMeasure (Real.pi / 2)
private abbrev c := actualOrdinaryRightSiblingMean / 2

/-- There is an original branch of depth at most h and an ancestor on
it whose remaining right-sibling sum fails its linear lower estimate. -/
def actualOrdinaryRightSiblingSegmentFailure (h : ℕ) (a : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ p ∈ actualOrdinaryRightSiblingPaths u, p.length ≤ h ∧
      ∃ d ≤ p.length, ((p.drop d).sum : ℝ) ≤ c * ((p.length-d : ℕ) : ℝ) - a}

private theorem actualOrdinaryRightSiblingSegment_moment_le_one :
    ∃ q : ℝ, 0 < q ∧ actualOrdinaryRightSiblingOneStepMass
      (fun j => ENNReal.ofReal (Real.exp (-q * ((j : ℝ)-c)))) ≤ 1 := by
  by_cases hm : 0 < actualOrdinaryRightSiblingMean
  · let s := actualOrdinaryRightSiblingMean / 4
    have hs : 0 < s := div_pos hm (by norm_num)
    obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp
      (actualOrdinaryRightSiblingStepLaw_centered_exponential_bound s hs)
    let q := δ / 2
    have hq : 0 < q := half_pos hδ
    have hMem : dist (-q) (0 : ℝ) < δ := by
      rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hq]
      exact half_lt_self hδ
    have hMom := hD (y := -q) hMem
    rw [abs_neg,abs_of_pos hq] at hMom
    refine ⟨q,hq,?_⟩
    rw [← actualOrdinaryRightSiblingStepLaw_lintegral]
    let f (j : ℕ) := ENNReal.ofReal
      (Real.exp (-q * ((j : ℝ)-actualOrdinaryRightSiblingMean)))
    have hMeas : Measurable f := measurable_of_countable _
    have hEq (j : ℕ) : ENNReal.ofReal (Real.exp (-q * ((j : ℝ)-c))) =
        ENNReal.ofReal (Real.exp (-(q*c))) * f j := by
      unfold f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    simp_rw [hEq]
    rw [lintegral_const_mul _ hMeas]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(q*c))) * ENNReal.ofReal (Real.exp (s*q)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(q*c)+s*q)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      _ ≤ 1 := by
        rw [← ENNReal.ofReal_one,← Real.exp_zero]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        dsimp only [s,c]
        nlinarith [mul_nonneg hq.le hm.le]
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [← actualOrdinaryRightSiblingStepLaw_lintegral]
    calc
      _ ≤ ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂actualOrdinaryRightSiblingStepLaw := by
        apply lintegral_mono
        intro j
        have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) (by norm_num)
        have hj : c ≤ (j : ℝ) := hc.trans (Nat.cast_nonneg j)
        have hexp : -(1 : ℝ) * ((j : ℝ) - c) ≤ 0 := by
          simpa only [neg_mul, one_mul] using (neg_nonpos.mpr (sub_nonneg.mpr hj))
        calc
          _ ≤ ENNReal.ofReal (Real.exp 0) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)
          _ = _ := by simp
      _ = 1 := by simp

/-- A union bound over the starting and ending generations gives an
exponential error margin uniformly for all original branch segments. -/
theorem actualOrdinaryRightSiblingSegmentFailure_measure_le :
    ∃ q : ℝ, 0 < q ∧ ∀ (h : ℕ) (a : ℝ), μ (actualOrdinaryRightSiblingSegmentFailure h a) ≤
      ((h+1 : ℕ) : ℝ≥0∞)^2 * ENNReal.ofReal (Real.exp (-(q*a))) := by
  obtain ⟨q,hq,hMom⟩ := actualOrdinaryRightSiblingSegment_moment_le_one
  refine ⟨q,hq,?_⟩
  intro h a
  let A (j : Fin (h+1) × Fin (h+1)) :=
    actualOrdinaryRightSiblingSegmentTailSet j.1.val j.2.val (-q) c (q*a)
  have hIncl : actualOrdinaryRightSiblingSegmentFailure h a ⊆ ⋃ j, A j := by
    rintro t ⟨u,rfl,p,hp,hLen,d,hd,hBad⟩
    let k := p.length-d
    have hk : k ≤ h := (Nat.sub_le _ _).trans hLen
    apply mem_iUnion.mpr
    refine ⟨⟨⟨d,Nat.lt_succ_of_le (hd.trans hLen)⟩,⟨k,Nat.lt_succ_of_le hk⟩⟩,
      u,rfl,p,hp,?_ ,?_⟩
    · change p.length = d + k
      omega
    · change q*a ≤ -q * (((p.drop d).sum : ℝ) - c * (k : ℝ))
      nlinarith only [mul_le_mul_of_nonneg_left hBad hq.le]
  have hBound (j : Fin (h+1) × Fin (h+1)) :
      μ (A j) ≤ ENNReal.ofReal (Real.exp (-(q*a))) := by
    refine (actualOrdinaryRightSiblingSegmentTailSet_measure_le ..).trans ?_
    calc
      _ ≤ 1 / ENNReal.ofReal (Real.exp (q*a)) := by
        apply ENNReal.div_le_div_right _ _
        simpa only [one_pow] using pow_le_pow_left' hMom j.2.val
      _ = _ := by
        rw [← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (Real.exp_pos _),one_div,← Real.exp_neg]
  calc
    _ ≤ μ (⋃ j, A j) := measure_mono hIncl
    _ ≤ ∑' j, μ (A j) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin (h+1) × Fin (h+1), ENNReal.ofReal (Real.exp (-(q*a))) :=
      ENNReal.tsum_le_tsum hBound
    _ = _ := by
      simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Nat.cast_mul,pow_two]

end WP.V5.Brownian.BC.OrdinaryOffspring
