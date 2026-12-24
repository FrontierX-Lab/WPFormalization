import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions
import Mathlib.Tactic

/-! Completeness for probability measures in the measurable-event supremum convention.
The limiting measure is constructed from uniform convergence of the event probabilities.
Kuksin--Shirikyan (2012), Theorem1.2.15(i), printed13; Prop1.2.7, eq(1.22),
printed10, fixes factor1. Polish standing printed6--7; a compatible Polish
upgrade preserves the literal original sigma of a standard-Borel space.
Root exact approval ff193fc0b9999ce073ffe44df4edb3cc6630b4989ee5e08a2385879cd3e726fd. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal
universe u
namespace WP.V5.Local.WindowProbability.Classical
theorem probability_tv_complete (E : Type u) [MeasurableSpace E] [StandardBorelSpace E]
    (μ : ℕ → Measure E) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      WP.V5.Local.Factorial.totalVariationDistance (μ m) (μ n) < ε) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      Tendsto (fun n => WP.V5.Local.Factorial.totalVariationDistance (μ n) ν) atTop (𝓝 0) := by
  classical
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hμ
  let distTV := WP.V5.Local.Factorial.totalVariationDistance (β := E)
  let p (n : ℕ) (A : Set E) : ℝ := (μ n A).toReal
  have hp0 (n : ℕ) (A : Set E) : 0 ≤ p n A := ENNReal.toReal_nonneg
  have hp1 (n : ℕ) (A : Set E) : p n A ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (prob_le_one (μ := μ n) (s := A))
  have hTV (m n : ℕ) (A : Set E) (hA : MeasurableSet A) :
      |p m A - p n A| ≤ distTV (μ m) (μ n) := by
    change |p m A - p n A| ≤ sSup (range
      (fun B : {B : Set E // MeasurableSet B} => |p m B.val - p n B.val|))
    apply le_csSup
    swap
    · exact ⟨⟨A,hA⟩,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨B, rfl⟩
    exact abs_le.mpr ⟨by linarith [hp0 m B, hp1 n B], by linarith [hp1 m B, hp0 n B]⟩
  let v (A : Set E) : ℝ := limUnder atTop (fun n => p n A)
  have hv (A : Set E) (hA : MeasurableSet A) :
      Tendsto (fun n => p n A) atTop (𝓝 (v A)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact (hTV m n A hA).trans_lt (hN m n hm hn)⟩
  have hv0 (A : Set E) (hA : MeasurableSet A) : 0 ≤ v A :=
    ge_of_tendsto' (hv A hA) (fun n => hp0 n A)
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ A : Set E,
      MeasurableSet A → |p n A - v A| ≤ ε := by
    obtain ⟨N,hN⟩ := hC ε hε
    refine ⟨N, fun n hn A hA => ?_⟩
    apply le_of_tendsto ((tendsto_const_nhds.sub (hv A hA)).abs)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hTV n m A hA).trans (hN n m hn hm).le
  have hEmpty : v ∅ = 0 :=
    tendsto_nhds_unique (hv ∅ MeasurableSet.empty) (by simpa only [p, measure_empty, ENNReal.toReal_zero]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hFull : v univ = 1 :=
    tendsto_nhds_unique (hv univ MeasurableSet.univ) (by simpa only [p, measure_univ, ENNReal.toReal_one]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hSigma {f : ℕ → Set E} (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) :
      ENNReal.ofReal (v (⋃ i, f i)) = ∑' i, ENNReal.ofReal (v (f i)) := by
    let finiteUnion (k : ℕ) := ⋃ i ∈ Finset.range k, f i
    let A := ⋃ i, f i
    have hPartial (k : ℕ) : MeasurableSet (finiteUnion k) :=
      MeasurableSet.biUnion (Finset.range k).countable_toSet (fun i _ => hf i)
    have hA : MeasurableSet A := MeasurableSet.iUnion hf
    have hMono : Monotone finiteUnion := by
      intro i j hij
      exact biUnion_mono (Finset.range_mono hij) (fun _ _ => Subset.rfl)
    have hUnion : (⋃ k, finiteUnion k) = A := by
      ext x
      simp only [finiteUnion, A, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨k,i,_,hi⟩
        exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,i,Nat.lt_succ_self i,hi⟩
    have hLimit : Tendsto (fun k => v (finiteUnion k)) atTop (𝓝 (v A)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := hUniform (ε / 4) (by positivity)
      have hu : Tendsto (fun k => μ N (finiteUnion k)) atTop (𝓝 (μ N A)) := by
        rw [← hUnion, hMono.measure_iUnion]
        exact tendsto_atTop_iSup (fun i j hij => measure_mono (hMono hij))
      have hReal : Tendsto (fun k => p N (finiteUnion k)) atTop (𝓝 (p N A)) :=
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu
      obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hReal (ε / 4) (by positivity)
      refine ⟨K,fun k hk => ?_⟩
      specialize hK k hk
      have hp := hN N le_rfl (finiteUnion k) (hPartial k)
      have ha := hN N le_rfl A hA
      rw [Real.dist_eq] at hK ⊢
      rw [abs_le] at hp ha
      rw [abs_lt] at hK ⊢
      exact ⟨by linarith [hp.2, ha.1, hK.1], by linarith [hp.1, ha.2,hK.2]⟩
    have hSums (k : ℕ) : v (finiteUnion k) = ∑ i ∈ Finset.range k, v (f i) := by
      apply tendsto_nhds_unique (hv (finiteUnion k) (hPartial k))
      have hEq (n : ℕ) : p n (finiteUnion k) = ∑ i ∈ Finset.range k, p n (f i) := by
        change (μ n (finiteUnion k)).toReal = ∑ i ∈ Finset.range k, (μ n (f i)).toReal
        rw [show μ n (finiteUnion k) = ∑ i ∈ Finset.range k, μ n (f i) from
          measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hf i),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      simp only [hEq]
      exact tendsto_finsetSum _ (fun i _ => hv (f i) (hf i))
    symm
    apply HasSum.tsum_eq
    apply (ENNReal.hasSum_iff_tendsto_nat _).mpr
    have hENN : Tendsto (fun k => ENNReal.ofReal (v (finiteUnion k))) atTop (𝓝 (ENNReal.ofReal (v A))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimit
    simpa only [hSums, ENNReal.ofReal_sum_of_nonneg (fun i _ => hv0 (f i) (hf i))] using hENN
  let ν : Measure E := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (v A)) (by simp [hEmpty])
    (fun _ hF hD => hSigma hF hD)
  have hν (A : Set E) (hA : MeasurableSet A) : ν A = ENNReal.ofReal (v A) :=
    Measure.ofMeasurable_apply A hA
  have hProb : IsProbabilityMeasure ν := ⟨by rw [hν univ MeasurableSet.univ, hFull, ENNReal.ofReal_one]⟩
  refine ⟨ν, hProb, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hUniform (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hRange : (Set.range (fun A : {A : Set E // MeasurableSet A} =>
      |p n A.val - (ν A.val).toReal|)).Nonempty :=
    ⟨_, ⟨⟨univ,MeasurableSet.univ⟩,rfl⟩⟩
  have hUpper : distTV (μ n) ν ≤ ε / 2 := by
    apply csSup_le hRange
    rintro _ ⟨A,rfl⟩
    change |p n A.val - (ν A.val).toReal| ≤ ε / 2
    rw [hν A.val A.property, ENNReal.toReal_ofReal (hv0 A.val A.property)]
    exact hN n hn A.val A.property
  have hNonneg : 0 ≤ distTV (μ n) ν := by
    obtain ⟨a,⟨A, rfl⟩⟩ := hRange
    apply (abs_nonneg _).trans
    refine le_csSup ⟨ε / 2,?_⟩ ⟨A,rfl⟩
    rintro _ ⟨B,rfl⟩
    change |p n B.val - (ν B.val).toReal| ≤ ε / 2
    rw [hν B.val B.property, ENNReal.toReal_ofReal (hv0 B.val B.property)]
    exact hN n hn B.val B.property
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  exact hUpper.trans_lt (by linarith)
end WP.V5.Local.WindowProbability.Classical
