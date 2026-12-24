import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLeafResidualTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryConditionalWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringLocalLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringAperiodicity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialCoordinates

/-! Under the original fixed black-tree size, the true number of physical
leaves has a tight residual at the square-root scale. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot WP.V5.Brownian.BC.Geometry

private abbrev markedLength (t : FiniteTree) := (ordinaryMarkedWordReadout t).length

private theorem measurable_markedLength : Measurable markedLength :=
  (measurable_of_countable List.length).comp measurable_ordinaryMarkedWordReadout

private theorem markedLength_eq_degreeLength (t : FiniteTree) :
    markedLength t = (ordinaryDegreeWordReadout t).length := by
  rw [← ordinaryMarkedWordReadout_map_fst,List.length_map]

/-- The original angular probability conditioned on its actual number
of black vertices, before changing the conditioning to physical leaves. -/
def originalOrdinaryCriticalBlackSizeLaw (n : ℕ) : Measure FiniteTree :=
  let ν := criticalTreeMeasure (Real.pi / 2)
  let W := {t : FiniteTree | markedLength t = n}
  (ν W)⁻¹ • ν.restrict W

theorem originalOrdinaryCriticalBlackSizeLaw_map_spatial (n : ℕ) :
    (originalOrdinaryCriticalBlackSizeLaw n).map ordinarySpatialCoordinates =
      originalOrdinarySpatialBlackSizeLaw n := by
  unfold originalOrdinaryCriticalBlackSizeLaw originalOrdinarySpatialBlackSizeLaw
  simp only [markedLength_eq_degreeLength]

theorem originalOrdinaryBlackSize_mass_eq_firstPassage {n : ℕ} (hn : n ≠ 0) :
    (criticalTreeMeasure (Real.pi / 2)).real {t | markedLength t = n} =
      actualBCOffspringFirstPassageMass n := by
  let _ : NeZero n := ⟨hn⟩
  let W : Set (List ℕ) := {v | v.length = n}
  have hW : MeasurableSet W := W.to_countable.measurableSet
  simp only [markedLength_eq_degreeLength,actualBCOffspringFirstPassageMass, dite_eq_right hn,
    measureReal_def]
  change ((criticalTreeMeasure (Real.pi / 2)) (ordinaryDegreeWordReadout ⁻¹' W)).toReal = _
  rw [← Measure.map_apply measurable_ordinaryDegreeWordReadout hW]
  exact congrArg ENNReal.toReal originalOrdinaryDegreeWordLaw_length_mass

private theorem reads_linearBlackWord (k : ℕ) :
    ReadsOffspringWord 1 (List.replicate k 1 ++ [0]) 0 := by
  induction k with
  | zero => exact ReadsOffspringWord.step (.empty 0)
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ReadsOffspringWord.step ih

/-- Every positive genuine black size has positive angular mass. A
unary chain followed by one leaf provides an explicit admissible word. -/
theorem originalOrdinaryBlackSize_mass_pos (n : ℕ) (hn : 0 < n) :
    0 < (criticalTreeMeasure (Real.pi / 2)) {t | markedLength t = n} := by
  let k := n - 1
  let w := List.replicate k 1 ++ [0]
  let W : Set (List ℕ) := {v | v.length = n}
  have hw : w ∈ W := by
    change w.length = n
    simp only [w,List.length_append,List.length_replicate,List.length_singleton,k]
    omega
  have hA : 0 < originalOrdinaryDegreeWordLaw {w} := by
    rw [originalOrdinaryDegreeWordLaw_atom w (reads_linearBlackWord k)]
    simp only [w,List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.prod_append,
      List.prod_replicate,List.prod_cons,List.prod_nil,mul_one]
    exact ENNReal.mul_pos (pow_ne_zero _ original_one_offspring_weight_pos.ne')
      original_zero_offspring_weight_pos.ne'
  have hPos := hA.trans_le (measure_mono (singleton_subset_iff.mpr hw))
  have hW : MeasurableSet W := W.to_countable.measurableSet
  change 0 < ((criticalTreeMeasure (Real.pi / 2)).map ordinaryDegreeWordReadout) W at hPos
  rw [Measure.map_apply measurable_ordinaryDegreeWordReadout hW] at hPos
  have hSet : {t : FiniteTree | markedLength t = n} = ordinaryDegreeWordReadout ⁻¹' W := by
    ext t
    change markedLength t = n ↔ (ordinaryDegreeWordReadout t).length = n
    rw [markedLength_eq_degreeLength]
  rw [hSet]
  exact hPos

/-- The original fixed-black-size law is normalized at every positive
black-tree size. -/
theorem originalOrdinaryCriticalBlackSizeLaw_probability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (originalOrdinaryCriticalBlackSizeLaw n) := by
  let ν := criticalTreeMeasure (Real.pi / 2)
  let _ : IsProbabilityMeasure ν :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let W : Set FiniteTree := {t | markedLength t = n}
  constructor
  change ((ν W)⁻¹ • ν.restrict W) univ = 1
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (originalOrdinaryBlackSize_mass_pos n hn).ne' (measure_ne_top ν W)]

/-- The unnormalized angular mass of the true residual at fixed black
size has a Gaussian tail with the same first-passage decay (n^{-3/2}). -/
theorem originalOrdinaryBlackSize_redResidual_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ B : ℝ, 0 ≤ B →
      criticalTreeMeasure (Real.pi / 2)
        {t | markedLength t = n ∧ B ≤ |originalOrdinaryMarkedScaledRedResidual t|} ≤
      ENNReal.ofReal (C * Real.exp (-B ^ 2 / 4) * Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by
  classical
  obtain ⟨A,hA,hEnv⟩ := originalOrdinaryMarked_length_leaves_gaussian_envelope
  let C := A * (2 * Real.exp (2 * (1 / 4)) * (1 + (1 / 4 : ℝ)⁻¹))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn B hB
  let ν := criticalTreeMeasure (Real.pi / 2)
  let _ : IsProbabilityMeasure ν :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let x : ℝ := n
  let s := Real.sqrt x
  let b := x * actualBCMarkedRedMean
  have hx : 0 < x := Nat.cast_pos.2 (by omega)
  have hs : 1 ≤ s := by
    rw [show s = Real.sqrt x from rfl,Real.le_sqrt (by norm_num) hx.le]
    have h : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
    norm_num
    linarith
  let S (l : ℕ) : Set FiniteTree := {t | markedLength t = n ∧ t.1.numLeaves = l}
  let good (l : ℕ) : Prop := B ≤ |((l : ℝ) - b) / s|
  let E (l : ℕ) := if good l then S l else ∅
  let D : Set FiniteTree :=
    {t | markedLength t = n ∧ B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  have hCover : D ⊆ ⋃ l, E l := by
    intro t ht
    have hg : good t.1.numLeaves := by
      simpa only [good,b,s,x,originalOrdinaryMarkedScaledRedResidual,ht.1,
        ordinaryMarkedLeafResidual] using ht.2
    refine mem_iUnion.mpr ⟨t.1.numLeaves,?_⟩
    rw [show E t.1.numLeaves = S t.1.numLeaves from ite_eq_left hg]
    exact ⟨ht.1,rfl⟩
  let β := A * Real.exp (-B ^ 2 / 4) / x ^ 2
  let f (l : ℕ) := Real.exp (-(1 / 4 : ℝ) * (((l : ℝ) - b) / s) ^ 2)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hAtom (l : ℕ) : ν (E l) ≤ ENNReal.ofReal β * ENNReal.ofReal (f l) := by
    by_cases hg : good l
    · rw [show E l = S l from ite_eq_left hg]
      let z := ((l : ℝ) - b) / s
      have hSquare : B ^ 2 ≤ z ^ 2 := by
        have h12 : B ^ 2 ≤ |z| ^ 2 := (sq_le_sq₀ hB (abs_nonneg _)).2 hg
        rwa [sq_abs] at h12
      have hSq : z ^ 2 = (ordinaryMarkedLeafResidual n l) ^ 2 / x := by
        rw [show z = ((l : ℝ) - b) / s from rfl,div_pow,show s ^ 2 = x from Real.sq_sqrt hx.le]
        rfl
      have hExp : Real.exp (-(ordinaryMarkedLeafResidual n l)^2 / (2*x)) ≤
          Real.exp (-B^2/4) * f l := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change -_ / (2*x) ≤ -B^2/4 + -(1/4 : ℝ) * z^2
        rw [show -(ordinaryMarkedLeafResidual n l)^2 / (2*x) = -z^2/2 by
          rw [hSq]; ring]
        nlinarith
      have hMass : x^2 * (ν (S l)).toReal ≤ A * Real.exp (-B^2 / 4) * f l :=
        (hEnv n hn l).trans ((mul_le_mul_of_nonneg_left hExp hA).trans_eq (mul_assoc _ _ _).symm)
      rw [← ENNReal.ofReal_mul hβ]
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (mul_nonneg hβ (Real.exp_pos _).le)).2
      rw [show β * f l = (A * Real.exp (-B^2 / 4) * f l) / x^2 by dsimp [β]; ring]
      exact (le_div_iff₀ (sq_pos_of_pos hx)).2 (by simpa only [mul_comm] using hMass)
    · rw [show E l = ∅ from ite_eq_right hg, measure_empty]
      exact zero_le
  change ν D ≤ _
  calc
    ν D ≤ ∑' l : ℕ, ν (E l) := (measure_mono hCover).trans (measure_iUnion_le _)
    _ ≤ ∑' l : ℕ, ENNReal.ofReal β * ENNReal.ofReal (f l) := ENNReal.tsum_le_tsum hAtom
    _ ≤ ENNReal.ofReal β *
        ENNReal.ofReal (2 * Real.exp (2 * (1/4)) * (1 + (1/4 : ℝ)⁻¹) * s) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact actualOrdinary_shiftedGaussian_tsum_le (1/4) (by norm_num) b s hs
    _ = _ := by
      rw [← ENNReal.ofReal_mul hβ]
      congr 1
      dsimp [β,C,s,x]
      ring

/-- At the original fixed black-tree size the true normalized physical
leaf residual is tight. No conditioning of the angular labels on red
marks is needed for this estimate. -/
theorem originalOrdinaryBlackSize_redResidual_tight (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, (originalOrdinaryCriticalBlackSizeLaw n).real
      {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|} ≤ ε := by
  obtain ⟨C,hC,hMass⟩ := originalOrdinaryBlackSize_redResidual_mass
  let σ := actualBCOffspringSigma
  let L := (Real.sqrt (2 * Real.pi))⁻¹
  let b := L / 2
  have hσ : 0 < σ := actualBCOffspringSigma_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := half_pos hL
  have hLower := actualBCOffspring_firstPassage_local_limit.eventually
    (lt_mem_nhds (show b < L from half_lt_self hL))
  have hNeg : Tendsto (fun B : ℝ => -B^2 / 4) atTop atBot := by
    have hPow : Tendsto (fun B : ℝ => B^2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa only [Function.comp_def,neg_div] using
      tendsto_neg_atTop_atBot.comp (hPow.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
  have hExp : Tendsto (fun B : ℝ => (C * σ / b) * Real.exp (-B^2 / 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp hNeg).const_mul (C * σ / b)
  obtain ⟨B,hB,hCut⟩ : ∃ B : ℝ, 0 ≤ B ∧ (C * σ / b) * Real.exp (-B^2 / 4) < ε :=
    ((eventually_ge_atTop (0 : ℝ)).and (hExp.eventually (gt_mem_nhds hε))).exists
  refine ⟨B,hB,?_⟩
  filter_upwards [hLower,eventually_ge_atTop 2] with n hl hn
  let ν := criticalTreeMeasure (Real.pi / 2)
  let _ : IsProbabilityMeasure ν :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let W : Set FiniteTree := {t | markedLength t = n}
  let E : Set FiniteTree := {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  let x : ℝ := n
  let s := Real.sqrt x
  let d := σ * s * x
  have hx : 0 < x := Nat.cast_pos.2 (by omega)
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hd : 0 < d := mul_pos (mul_pos hσ hs) hx
  have hAtom : ν.real W = actualBCOffspringFirstPassageMass n :=
    originalOrdinaryBlackSize_mass_eq_firstPassage (by omega)
  have hL₀ : b / d ≤ ν.real W := by
    apply (div_le_iff₀ hd).2
    rw [hAtom,mul_comm]
    exact hl.le
  have hInv : (ν.real W)⁻¹ ≤ d / b := by
    have hPos := div_pos hb hd
    simpa only [inv_div] using (inv_le_inv₀ (hPos.trans_le hL₀) hPos).mpr hL₀
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const measurable_originalOrdinaryMarkedScaledRedResidual.abs
  have hUpper := hMass n hn B hB
  have hBound : ν.real (E ∩ W) ≤ C * Real.exp (-B^2 / 4) * s / x^2 := by
    rw [inter_comm]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp hUpper
  change ((ν W)⁻¹ • ν.restrict W).real E ≤ _
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (ν.real W)⁻¹ * ν.real (E ∩ W) ≤ _
  calc
    _ ≤ (d / b) * (C * Real.exp (-B^2 / 4) * s / x^2) := by gcongr
    _ = (C * σ / b) * Real.exp (-B^2 / 4) := by
      have hS : s^2 = x := Real.sq_sqrt hx.le
      calc
        _ = (C * σ / b) * Real.exp (-B^2 / 4) * (s^2/x) := by
          dsimp only [d]
          field_simp [hb.ne',hx.ne']
        _ = _ := by rw [hS,div_self hx.ne',mul_one]
    _ ≤ _ := hCut.le

end WP.V5.Brownian.BC.OrdinaryOffspring
