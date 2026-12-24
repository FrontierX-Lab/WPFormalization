import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Math.Probability.BrownianMinimumReflection
import Papers.WP.Proof.Probability.Skorokhod.Representation
import Papers.WP.Proof.Probability.V5SpineClassical.ErgodicPointwise
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Tactic

/-! Faithful classical statement proposals for Task2. These temporary theorem
admissions do not prove any BC/WP identification or construct a Brownian plane. -/
noncomputable section
namespace WP.V5.Brownian.Classical
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

/-- The sup-events, not twice-sup-events, total variation convention. -/
def totalVariationDistance {E : Type*} [MeasurableSpace E]
    (P Q : ProbabilityMeasure E) : ℝ :=
  sSup {r : ℝ | ∃ A : Set E, MeasurableSet A ∧ r = |P.toMeasure.real A - Q.toMeasure.real A|}

/-- v5:ext:bp-maximal-coupling. The state space is standard Borel and the
coupling is a genuine probability on the product, with exact marginals. -/
theorem maximal_coupling {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (P Q : ProbabilityMeasure E) :
    ∃ R : ProbabilityMeasure (E × E),
      R.toMeasure.map Prod.fst = P.toMeasure ∧
      R.toMeasure.map Prod.snd = Q.toMeasure ∧
      R.toMeasure.real {p | p.1 ≠ p.2} = totalVariationDistance P Q := by
  let m := P.toMeasure + Q.toMeasure
  let f := P.toMeasure.rnDeriv m
  let g := Q.toMeasure.rnDeriv m
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  let common := m.withDensity (fun x => min (f x) (g x))
  let leftRest := m.withDensity (fun x => f x - g x)
  let rightRest := m.withDensity (fun x => g x - f x)
  have decompose (a b : E → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
      m.withDensity (fun x => min (a x) (b x)) +
        m.withDensity (fun x => a x - b x) = m.withDensity a := by
    change m.withDensity (fun x => min (a x) (b x)) + m.withDensity (a - b) = _
    rw [← withDensity_add_right _ (ha.sub hb)]
    congr 1
    funext x
    change min (a x) (b x) + (a x - b x) = a x
    by_cases h : a x ≤ b x
    · simp [min_eq_left h,tsub_eq_zero_of_le h]
    · rw [min_eq_right (le_of_not_ge h), add_comm, tsub_add_cancel_of_le (le_of_not_ge h)]
  have le_sum (a b : Measure E) : a ≤ a + b := Measure.le_iff.mpr (fun A _ => by
    rw [Measure.add_apply]
    exact le_self_add)
  have le_sum_right (a b : Measure E) : b ≤ a + b := by
    rw [add_comm]
    exact le_sum b a
  have hP : common + leftRest = P.toMeasure :=
    (decompose f g hf hg).trans (Measure.withDensity_rnDeriv_eq _ _
      (Measure.absolutelyContinuous_of_le (le_sum P.toMeasure Q.toMeasure)))
  have hQ : common + rightRest = Q.toMeasure := by
    have heq : common = m.withDensity (fun x => min (g x) (f x)) := by
      simp only [common, min_comm]
    rw [heq, decompose g f hg hf]
    exact Measure.withDensity_rnDeriv_eq _ _
      (Measure.absolutelyContinuous_of_le (le_sum_right P.toMeasure Q.toMeasure))
  have hCL : common ≤ P.toMeasure := hP ▸ le_sum common leftRest
  have hL : leftRest ≤ P.toMeasure := hP ▸ le_sum_right common leftRest
  have hR : rightRest ≤ Q.toMeasure := hQ ▸ le_sum_right common rightRest
  let _ : IsFiniteMeasure common := isFiniteMeasure_of_le P.toMeasure hCL
  let _ : IsFiniteMeasure leftRest := isFiniteMeasure_of_le P.toMeasure hL
  let _ : IsFiniteMeasure rightRest := isFiniteMeasure_of_le Q.toMeasure hR
  let d := leftRest univ
  have hdTop : d ≠ ⊤ := measure_ne_top _ _
  have hMass (A : Set E) :
      P.toMeasure.real A - Q.toMeasure.real A = leftRest.real A - rightRest.real A := by
    rw [← hP, ← hQ]
    simp only [measureReal_def,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hdRight : rightRest univ = d := by
    apply (ENNReal.add_right_inj (a := common univ) (measure_ne_top _ _)).mp
    change common univ + rightRest univ = common univ + leftRest univ
    rw [← Measure.add_apply common rightRest, ← Measure.add_apply common leftRest,
      hQ, hP, measure_univ, measure_univ]
  let S := {x : E | g x < f x}
  have hS : MeasurableSet S := measurableSet_lt hg hf
  have hLeft : leftRest Sᶜ = 0 := by
    change m.withDensity (fun x => f x - g x) Sᶜ = 0
    rw [withDensity_apply _ hS.compl]
    calc
      _ = ∫⁻ x in Sᶜ, (0 : ℝ≥0∞) ∂m := setLIntegral_congr_fun hS.compl
        (fun x hx => tsub_eq_zero_of_le (le_of_not_gt hx))
      _ = 0 := lintegral_zero
  have hRight : rightRest S = 0 := by
    change m.withDensity (fun x => g x - f x) S = 0
    rw [withDensity_apply _ hS]
    calc
      _ = ∫⁻ x in S, (0 : ℝ≥0∞) ∂m := setLIntegral_congr_fun hS
        (fun x hx => tsub_eq_zero_of_le (le_of_lt hx))
      _ = 0 := lintegral_zero
  have hLeftS : leftRest S = d := by
    have he := measure_add_measure_compl (μ := leftRest) hS
    simpa only [hLeft,add_zero] using he
  have hAttain : |P.toMeasure.real S - Q.toMeasure.real S| = d.toReal := by
    rw [hMass,measureReal_def,measureReal_def,hLeftS,hRight,ENNReal.toReal_zero,sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have hTV : totalVariationDistance P Q = d.toReal := by
    let values := {r : ℝ | ∃ A : Set E, MeasurableSet A ∧
      r = |P.toMeasure.real A - Q.toMeasure.real A|}
    have hMem : d.toReal ∈ values := ⟨S,hS,hAttain.symm⟩
    have hMax : ∀ v ∈ values, v ≤ d.toReal := by
      rintro _ ⟨A,_,rfl⟩
      rw [hMass]
      have h₁ : leftRest.real A ≤ d.toReal := ENNReal.toReal_mono hdTop
        (measure_mono (subset_univ A))
      have h₂ : rightRest.real A ≤ d.toReal := ENNReal.toReal_mono hdTop
        (hdRight ▸ measure_mono (subset_univ A))
      have h₁₀ : 0 ≤ leftRest.real A := ENNReal.toReal_nonneg
      have h₂₀ : 0 ≤ rightRest.real A := ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_antisymm (csSup_le ⟨_,hMem⟩ hMax) (le_csSup ⟨_,hMax⟩ hMem)
  let D := {p : E × E | p.1 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hProdDiag : (leftRest.prod rightRest) D = 0 := by
    have hSub : D ⊆ (Sᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ S) := by
      intro p hp
      change p.1 = p.2 at hp
      by_cases h : p.1 ∈ S
      · exact Or.inr ⟨mem_univ _, hp ▸ h⟩
      · exact Or.inl ⟨h,mem_univ _⟩
    apply le_antisymm _ bot_le
    calc
      _ ≤ (leftRest.prod rightRest) ((Sᶜ ×ˢ univ) ∪ (univ ×ˢ S)) := measure_mono hSub
      _ ≤ (leftRest.prod rightRest) (Sᶜ ×ˢ univ) + (leftRest.prod rightRest) (univ ×ˢ S) :=
        measure_union_le _ _
      _ = 0 := by simp [Measure.prod_prod,hLeft,hRight]
  let res := d⁻¹ • (leftRest.prod rightRest)
  have hFirst : res.map Prod.fst = leftRest := by
    change (d⁻¹ • (leftRest.prod rightRest)).map Prod.fst = leftRest
    rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,smul_smul,hdRight]
    by_cases h : d = 0
    · have hzero : leftRest = 0 := Measure.measure_univ_eq_zero.mp h
      simp [hzero]
    · rw [ENNReal.inv_mul_cancel h hdTop,one_smul]
  have hSecond : res.map Prod.snd = rightRest := by
    change (d⁻¹ • (leftRest.prod rightRest)).map Prod.snd = rightRest
    rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,smul_smul]
    by_cases h : d = 0
    · have hzero : rightRest = 0 := Measure.measure_univ_eq_zero.mp (hdRight.trans h)
      simp [hzero]
    · change (d⁻¹ * d) • rightRest = rightRest
      rw [ENNReal.inv_mul_cancel h hdTop,one_smul]
  have hResUniform : res univ = d := by
    change res univ = leftRest univ
    rw [← hFirst,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  have hResDiag : res D = 0 := by simp [res,Measure.smul_apply,hProdDiag]
  let diagonal : E → E × E := fun x => (x,x)
  have hmDiag : Measurable diagonal := measurable_id.prodMk measurable_id
  let coupling := common.map diagonal + res
  have hCouplingFirst : coupling.map Prod.fst = P.toMeasure := by
    simp only [coupling,Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst hmDiag,hFirst]
    change common.map id + leftRest = _
    rw [Measure.map_id, hP]
  have hCouplingSecond : coupling.map Prod.snd = Q.toMeasure := by
    simp only [coupling,Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd hmDiag,hSecond]
    change common.map id + rightRest = _
    rw [Measure.map_id, hQ]
  have hProb : IsProbabilityMeasure coupling := by
    have h := congrArg (fun (μ : Measure E) => μ univ) hCouplingFirst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    exact ⟨h.trans measure_univ⟩
  refine ⟨⟨coupling,hProb⟩,hCouplingFirst,hCouplingSecond,?_⟩
  change (coupling Dᶜ).toReal = _
  rw [hTV]
  have hEmpty : diagonal ⁻¹' Dᶜ = ∅ := by ext x; simp [D,diagonal]
  change (((common.map diagonal) + res) Dᶜ).toReal = _
  rw [Measure.add_apply,Measure.map_apply hmDiag hD.compl,hEmpty,measure_empty,zero_add,
    measure_compl hD (by rw [hResDiag]; exact ENNReal.zero_ne_top),hResDiag,tsub_zero,hResUniform]

/-- v5:ext:bp-skorokhod. A weakly converging sequence of laws on a Polish
space has simultaneous copies converging almost surely on the actual product
path space. This statement has no WP-specific interface parameter. -/
theorem skorokhod_representation {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hweak : Tendsto P atTop (𝓝 Q)) :
    ∃ R : ProbabilityMeasure ((ℕ → E) × E),
      (∀ n, R.toMeasure.map (fun x => x.1 n) = (P n).toMeasure) ∧
      R.toMeasure.map Prod.snd = Q.toMeasure ∧
      ∀ᵐ x ∂R.toMeasure, Tendsto x.1 atTop (𝓝 x.2) :=
  WP.Probability.Skorokhod.original_skorokhod_representation P Q hweak

/-- Birkhoff in the stationary ergodic realization used by the source.
This theorem does not assert that the actual BC corrected chain is ergodic. -/
theorem stationary_ergodic_scaled_average {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (hT : Ergodic T μ)
    (Y : Ω → ℝ) (hY : Integrable Y μ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun h : ℕ =>
        (∑ i ∈ Finset.Icc 1 (Nat.floor ((h : ℝ) * t)), Y ((T^[i]) ω)) / (h : ℝ))
        atTop (𝓝 (t * ∫ ω, Y ω ∂μ)) :=
  WP.Probability.SpineClassical.stationary_ergodic_one_based_floor_average μ T hT Y hY t ht

/-- The reflection-principle portion of v5:ext:bp-brownian-minimum. -/
theorem brownian_minimum_reflection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B μ) (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ B t ω} =
        2 * (gaussianReal 0 1).real (Iic a) - 1 ∧
    μ.real {ω | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ B t ω} ≤ Real.sqrt (2 / Real.pi) * a :=
  WP.Probability.BrownianReflection.minimum_reflection μ B hB a ha

end WP.V5.Brownian.Classical
