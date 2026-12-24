import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingSegmentMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingConcentration
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.ChildTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSizeConditioning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original right-sibling sum error vanishes at the genuine
fixed-size half-type law on all depths within the diffusive range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem originalHalfType_size_atom_lower_three_halves :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ)^(-3 / 2 : ℝ) ≤
        (criticalTreeMeasure (Real.pi / 2)).real {t : FiniteTree | t.1.numLeaves = N} := by
  let c := NativeTVApplication.childTailConstant / 2
  have hc : 0 < c := half_pos NativeTVApplication.childTailConstant_pos
  refine ⟨c, hc, ?_⟩
  have hDen := NativeTVApplication.ordinaryLeafMass_regularVariation.eventually
    (lt_mem_nhds (show c < NativeTVApplication.childTailConstant by
      dsimp [c]
      linarith [NativeTVApplication.childTailConstant_pos]))
  filter_upwards [hDen, eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  have hPower := Real.rpow_pos_of_pos (Nat.cast_pos.2 hNpos : 0 < (N : ℝ))
    (-((3 : ℝ) / 2))
  change c * (N : ℝ)^(-3 / 2 : ℝ) ≤ (ordinaryLeafMass N).toReal
  rw [neg_div]
  exact (le_div_iff₀ hPower).1 hN.le

private theorem originalHalfType_size_atom_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c / (N : ℝ)^2 ≤
        (criticalTreeMeasure (Real.pi / 2)).real {t : FiniteTree | t.1.numLeaves = N} := by
  obtain ⟨c,hc,h⟩ := originalHalfType_size_atom_lower_three_halves
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hExp := Real.rpow_le_rpow_of_exponent_le h₁ (show (-2 : ℝ) ≤ -3 / 2 by norm_num)
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num,
    Real.rpow_neg ((zero_le_one : (0 : ℝ) ≤ 1).trans h₁),Real.rpow_natCast] at hExp
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hExp hc.le).trans hn

/-- Under the true fixed physical size law, uniformly up to any fixed
multiple of the square-root size, the original right-sibling sums
agree after rescaling with their mean times the true ordinary depth. -/
theorem originalHalfType_fixedSize_rightSiblingErrorBelow_vanishes
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) (κ : ℕ → ℕ)
    (hκ : ∀ᶠ N : ℕ in atTop, (κ N : ℝ) ≤ K * Real.sqrt (N : ℝ)) :
    Tendsto (fun N : ℕ => (fixedSizeTreeMeasure (Real.pi / 2) N).real
      (actualOrdinaryRightSiblingErrorBelow (κ N) (ε * Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
  let θ := Real.pi / 2
  have hθ : θ ∈ Ico 0 Real.pi := halfType.property
  let μ := criticalTreeMeasure θ
  obtain ⟨b,hb,hBound⟩ := actualOrdinaryRightSiblingErrorBelow_measure_le K ε hK hε
  obtain ⟨c,hc,hAtom⟩ := originalHalfType_size_atom_lower
  have hSqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun N : ℕ => (2 * (K + 1) / c) *
      ((Real.sqrt (N : ℝ))^5 * Real.exp (-(b * Real.sqrt (N : ℝ))))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 b hb).comp hSqrt
    simpa only [Function.comp_def,show (5 : ℝ) = (5 : ℕ) by norm_num,Real.rpow_natCast,
      neg_mul,mul_zero] using
      (tendsto_const_nhds (x := 2 * (K + 1) / c)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hAtom,hκ,eventually_gt_atTop (0 : ℕ),hSqrt.eventually_ge_atTop 1]
    with N hN hK' hN₀ hR
  let A : Set FiniteTree := {t | t.1.numLeaves = N}
  let r := Real.sqrt (N : ℝ)
  let E := actualOrdinaryRightSiblingErrorBelow (κ N) (ε * r)
  let M := (((κ N + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-(b * r)))))
  have hμ : fixedSizeTreeMeasure θ N E ≤ (μ A)⁻¹ * M := by
    rw [← CriticalNormalization.actual_fixedSize_is_critical_conditioning θ hθ N hN₀,
      ProbabilityTheory.cond_apply (ChildLaw.measurableSet_childSize N)]
    exact mul_le_mul_of_nonneg_left ((measure_mono inter_subset_right).trans
      (hBound r (κ N) (Real.sqrt_nonneg _) hK')) bot_le
  have hPos := CriticalNormalization.actual_critical_size_probability_positive_finite θ hθ N hN₀
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hTransfer := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPos.1.ne') hM) hμ
  have hDen : 0 < c / (N : ℝ)^2 := by positivity
  have hInv : (μ.real A)⁻¹ ≤ (N : ℝ)^2 / c := by
    simpa only [inv_div] using (inv_le_inv₀ (hDen.trans_le hN) hDen).mpr hN
  have hCount : ((κ N + 1 : ℕ) : ℝ) ≤ (K + 1) * r := by
    push_cast
    nlinarith
  have hSquare : r^2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  calc
    _ ≤ ((μ A)⁻¹ * M).toReal := hTransfer
    _ = (μ.real A)⁻¹ * (((κ N + 1 : ℕ) : ℝ) * (2 * Real.exp (-(b * r)))) := by
      change _ = (μ A).toReal⁻¹ * _
      simp only [M,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
        ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    _ ≤ ((N : ℝ)^2 / c) * (((K + 1) * r) * (2 * Real.exp (-(b * r)))) := by gcongr
    _ = _ := by
      change _ = (2 * (K + 1) / c) * (r^5 * Real.exp (-(b * r)))
      rw [← hSquare]
      ring


/-- A genuine unconditioned finite-tree probability bound transfers to
the actual fixed physical leaf law with a uniform polynomial cost. -/
theorem originalHalfType_fixedSize_event_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ E : Set FiniteTree, ∀ M : ℝ≥0∞,
      M ≠ ∞ → criticalTreeMeasure (Real.pi / 2) E ≤ M →
      (fixedSizeTreeMeasure (Real.pi / 2) N).real E ≤ ((N : ℝ)^2/c)*M.toReal := by
  let θ := Real.pi / 2
  let μ := criticalTreeMeasure θ
  obtain ⟨c,hc,hA⟩ := originalHalfType_size_atom_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [hA,eventually_gt_atTop (0 : ℕ)] with N hN hN₀
  intro E M hM hBound
  let A : Set FiniteTree := {t | t.1.numLeaves = N}
  have hPos := CriticalNormalization.actual_critical_size_probability_positive_finite
    θ halfType.property N hN₀
  have hU : fixedSizeTreeMeasure θ N E ≤ (μ A)⁻¹ * M := by
    rw [← CriticalNormalization.actual_fixedSize_is_critical_conditioning θ halfType.property N hN₀,
      ProbabilityTheory.cond_apply (ChildLaw.measurableSet_childSize N)]
    exact mul_le_mul_of_nonneg_left ((measure_mono inter_subset_right).trans hBound) bot_le
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPos.1.ne') hM) hU
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv] at hReal
  have hDen : 0 < c / (N : ℝ)^2 := by positivity
  have hInv : (μ.real A)⁻¹ ≤ (N : ℝ)^2/c := by
    simpa only [inv_div] using (inv_le_inv₀ (hDen.trans_le hN) hDen).mpr hN
  exact hReal.trans (mul_le_mul_of_nonneg_right hInv ENNReal.toReal_nonneg)

/-- All genuine ancestor-to-descendant segments satisfy the original
linear lower bound with a logarithmic error under physical leaf conditioning. -/
theorem originalHalfType_fixedSize_rightSiblingSegment_lower_uniform :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => (fixedSizeTreeMeasure (Real.pi/2) n).real
      (actualOrdinaryRightSiblingSegmentFailure n (L*Real.log ((n : ℝ)+1)))) atTop (𝓝 0) := by
  obtain ⟨q,hq,hTail⟩ := actualOrdinaryRightSiblingSegmentFailure_measure_le
  obtain ⟨b,hb,hTransfer⟩ := originalHalfType_fixedSize_event_bound
  let L := 6/q
  have hL : 0 < L := div_pos (by norm_num) hq
  refine ⟨L,hL,?_⟩
  have hLim : Tendsto (fun n : ℕ => b⁻¹*(((n : ℝ)+1)⁻¹)^2) atTop (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
      using (hInv.pow 2).const_mul b⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hTransfer] with n hn
  let x : ℝ := (n : ℝ)+1
  let u := L*Real.log x
  let E := actualOrdinaryRightSiblingSegmentFailure n u
  let A := ((n+1 : ℕ) : ℝ≥0∞)^2*ENNReal.ofReal (Real.exp (-(q*u)))
  have hA : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
  have hx : 0 < x := by dsimp [x]; positivity
  have hExp : Real.exp (-(q*u)) = (x^6)⁻¹ := by
    rw [show -(q*u) = -(6*Real.log x) by dsimp [u,L]; field_simp [hq.ne'],
      Real.exp_neg,show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hx]
  have hN : (n : ℝ)^2 ≤ x^2 := by
    dsimp [x]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hReal : A.toReal = x^2 * (x^6)⁻¹ := by
    change (((n + 1 : ℕ) : ℝ≥0∞)^2 * ENNReal.ofReal (Real.exp (-(q*u)))).toReal = _
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),hExp] <;>
      simp only [Nat.cast_add,Nat.cast_one,x]
  have h := hn E A hA (hTail n u)
  change (fixedSizeTreeMeasure (Real.pi/2) n).real E ≤ b⁻¹*(x⁻¹)^2
  calc
    _ ≤ ((n : ℝ)^2/b) * (x^2*(x^6)⁻¹) := by simpa only [hReal] using h
    _ ≤ (x^2/b)*(x^2*(x^6)⁻¹) := by gcongr
    _ = _ := by field_simp [hx.ne',hb.ne'] <;> ring

/-- Outside the true ancestry bad event, each segment length is bounded
by its original right-sibling mass and the prescribed additive cost. -/
theorem actualOrdinaryRightSiblingSuffix_length_le (t : OrdinaryExplorationTree) (H : ℕ)
    (A : ℝ) (hA : 0 ≤ A) (hGood : t.val.val ∉ actualOrdinaryRightSiblingSegmentFailure H A)
    (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t) (hP : p.length ≤ H) (d : ℕ) :
    (actualOrdinaryRightSiblingMean/2)*((p.drop d).length : ℝ) ≤ ((p.drop d).sum : ℝ)+A := by
  by_cases hd : d ≤ p.length
  · have h := lt_of_not_ge (fun h => hGood ⟨t,rfl,p,hp,hP,d,hd,h⟩)
    change (actualOrdinaryRightSiblingMean/2) * ((p.length-d : ℕ) : ℝ) - A <
      ((p.drop d).sum : ℝ) at h
    rw [List.length_drop]
    linarith only [h]
  · rw [List.drop_eq_nil_of_le (Nat.le_of_lt (lt_of_not_ge hd))]
    simp only [List.length_nil,Nat.cast_zero,mul_zero,List.sum_nil,zero_add]
    exact hA

end WP.V5.Brownian.BC.OrdinaryOffspring
