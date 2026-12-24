import Papers.WP.Proof.Probability.AnnularIntensity
import Papers.WP.Proof.Probability.PoissonSupport
import Papers.WP.Proof.Probability.PoissonVectorSums
import Mathlib.Probability.Independence.InfinitePi

/-! Construction of the actual Poisson point-process law from independent
finite-intensity laws on the layers of a compact exhaustion. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Classical

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The finite-intensity law on a layer, realized on configurations whose
support is deterministically contained in that layer. -/
def annularPoissonComponent (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] (n : ℕ) : ProbabilityMeasure (AnnularPointMeasure K n) :=
  poissonSupportedProbability (ν.restrict (exhaustionLayer K n))
    (finiteIntensityPoissonLaw (ν.restrict (exhaustionLayer K n)))
    (finiteIntensityPoissonLaw_isPoisson (ν.restrict (exhaustionLayer K n)))
    (exhaustionLayer_measurable K n) (annularIntensity_compl K ν n)

lemma annularPoissonComponent_windowCounts (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] (n : ℕ) {d : ℕ}
    (B : Fin d → RelCompactBorelWindow E) (hB : DisjointWindows E B) :
    HasLaw (fun ξ : AnnularPointMeasure K n => windowCountVector E B ξ.val)
      (productPoissonMeasure (windowRates E (ν.restrict (exhaustionLayer K n)) B))
      (annularPoissonComponent K ν n) :=
  poissonSupportedProbability_windowCounts _ _
    (finiteIntensityPoissonLaw_isPoisson (ν.restrict (exhaustionLayer K n)))
    (exhaustionLayer_measurable K n) (annularIntensity_compl K ν n) B hB

/-- The pushforward of the independent annular configuration laws by genuine
locally finite summation. -/
def annularPoissonProcessLaw (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] : ProbabilityMeasure (PointMeasure E) :=
  ⟨(Measure.infinitePi (fun n => (annularPoissonComponent K ν n :
      Measure (AnnularPointMeasure K n)))).map (annularPointMeasureSum K), inferInstance⟩

/-- Every finite disjoint family of relatively compact Borel windows has
exactly the product Poisson law at its actual intensity values. -/
theorem annularPoissonProcessLaw_isPoisson (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] :
    IsPoissonPointProcessLaw E ν (annularPoissonProcessLaw K ν) := by
  intro d B hB
  let P : Measure ((n : ℕ) → AnnularPointMeasure K n) :=
    Measure.infinitePi (fun n => (annularPoissonComponent K ν n : Measure (AnnularPointMeasure K n)))
  have : IsProbabilityMeasure P := inferInstance
  have hc : Measurable (windowCountVector E B) :=
    measurable_pi_iff.mpr fun i => pointMeasure_vague_count_measurable (B i)
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact
    (isCompact_iUnion (fun i : Fin d => (B i).compactClosure))
  have hBN (i : Fin d) : (B i).carrier ⊆ K N :=
    subset_closure.trans ((subset_iUnion (fun j : Fin d => closure (B j).carrier) i).trans hN)
  let Y : Fin (N + 1) → ((n : ℕ) → AnnularPointMeasure K n) → Fin d → ℕ :=
    fun n ξ => windowCountVector E B (ξ n.val).val
  have hindAll : iIndepFun
      (fun (n : ℕ) (ξ : (n : ℕ) → AnnularPointMeasure K n) => windowCountVector E B (ξ n).val) P :=
    iIndepFun_infinitePi (fun _ => hc.comp measurable_subtype_coe)
  have hind : iIndepFun Y P := iIndepFun.precomp Fin.val_injective hindAll
  have hLaw (n : Fin (N + 1)) : HasLaw (Y n)
      (productPoissonMeasure (windowRates E (ν.restrict (exhaustionLayer K n.val)) B)) P :=
    (annularPoissonComponent_windowCounts K ν n.val B hB).fun_comp
      (measurePreserving_eval_infinitePi
        (fun m => (annularPoissonComponent K ν m : Measure (AnnularPointMeasure K m))) n.val).hasLaw
  have hs := iIndepFun_hasLaw_sum_productPoisson P Y
    (fun n => windowRates E (ν.restrict (exhaustionLayer K n.val)) B) hind hLaw
  rw [annularIntensity_windowRates_sum K ν B hBN] at hs
  have hsumLaw : HasLaw (fun ξ => windowCountVector E B (annularPointMeasureSum K ξ))
      (productPoissonMeasure (windowRates E ν B)) P := by
    apply hs.congr
    apply Eventually.of_forall
    intro ξ
    funext i
    change (annularPointMeasureSum K ξ).count E (B i) =
      ∑ n : Fin (N + 1), (ξ n.val).val.count E (B i)
    rw [annularPointMeasureSum_count K ξ (B i) (hBN i)]
    exact Finset.sum_range _
  constructor
  · exact hc.aemeasurable
  · change (P.map (annularPointMeasureSum K)).map (windowCountVector E B) = _
    rw [Measure.map_map hc (annularPointMeasureSum_measurable K)]
    exact hsumLaw.map_eq

/-- The actual Poisson point process associated with any locally finite
intensity on an lcsc Hausdorff Borel space. Atomic intensities and repeated
points are included by the finite-sample construction. -/
def poissonPointProcessLaw (ν : Measure E) [IsLocallyFiniteMeasure ν] :
    ProbabilityMeasure (PointMeasure E) :=
  annularPoissonProcessLaw (CompactExhaustion.choice E) ν

theorem poissonPointProcessLaw_isPoisson (ν : Measure E) [IsLocallyFiniteMeasure ν] :
    IsPoissonPointProcessLaw E ν (poissonPointProcessLaw ν) :=
  annularPoissonProcessLaw_isPoisson (CompactExhaustion.choice E) ν

variable (E) in
/-- The original PPP existence target, with its original assumptions. -/
theorem poisson_point_process_exists_proved (ν : Measure E)
    [IsLocallyFiniteMeasure ν] [Measure.Regular ν] :
    ∃ Q : ProbabilityMeasure (PointMeasure E), IsPoissonPointProcessLaw E ν Q :=
  ⟨poissonPointProcessLaw ν, poissonPointProcessLaw_isPoisson ν⟩

end WP.Probability

