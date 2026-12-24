import Papers.WP.Proof.Probability.PointMeasureAtoms
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.MarkedPoissonPrefix
import Papers.WP.Proof.Probability.PoissonCountContinuity
import Papers.WP.Proof.Probability.PointMeasureCountReconstruction
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
Task2 proposals for the fixed v5 common probability definitions.
The underlying point measure, its C_c topology and its Borel structure are the
existing actual definitions. The all-finite-intensity PPP predicate is
proved equivalent to the relatively compact window formulation.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal CompactlySupported

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

/-- An actual Borel window with finite prescribed intensity; compactness is not required. -/
structure FiniteIntensityBorelWindow (ν : Measure E) where
  carrier : Set E
  measurableSet : MeasurableSet carrier
  finiteIntensity : ν carrier < ∞

/-- The full usual PPP count-law predicate. Joint count vectors take values in
ENNReal so no infinite random count is silently converted to zero. The target law
is supported on finite natural count vectors, and all its rates are finite. -/
def IsPoissonPointProcessLawAllFinite (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) : Prop :=
  ∀ d : ℕ, ∀ B : Fin d → FiniteIntensityBorelWindow E ν,
    Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier) →
      HasLaw
        (fun ξ : PointMeasure E => fun i : Fin d => ξ.toMeasure (B i).carrier)
        ((productPoissonMeasure (fun i => (ν (B i).carrier).toNNReal)).map
          (fun k : Fin d → ℕ => fun i => (k i : ℝ≥0∞))) Q

/-- The textbook evaluation-generated sigma algebra, explicitly separate from
PointMeasure's existing vague-Borel measurable-space instance. -/
abbrev pointMeasureEvaluationMeasurableSpace : MeasurableSpace (PointMeasure E) :=
  MeasurableSpace.comap
    (fun ξ : PointMeasure E => fun B : RelCompactBorelWindow E => ξ.toMeasure B.carrier)
    inferInstance

/-- An actual measurable random point-measure map. This contains no limit or
paper-specific theorem field. The probability on Ω is supplied when taking its law. -/
structure RandomPointProcess (Ω : Type*) [MeasurableSpace Ω] where
  toFun : Ω → PointMeasure E
  measurable : Measurable toFun

def RandomPointProcess.law {Ω : Type*} [MeasurableSpace Ω]
    (Ξ : RandomPointProcess E Ω) (P : ProbabilityMeasure Ω) :
    ProbabilityMeasure (PointMeasure E) := P.map Ξ.toFun

/-- A genuine countable positive-integer atomic representation. It is a property
of the existing measure, rather than an assumed field of PointMeasure. -/
def HasAtomicCountingRepresentation (ξ : PointMeasure E) : Prop :=
  ∃ S : Set E, S.Countable ∧
    ∃ multiplicity : S → ℕ,
      (∀ x, 0 < multiplicity x) ∧
      (∀ K : Set E, IsCompact K → (K ∩ S).Finite) ∧
      ξ.toMeasure = Measure.sum (fun x : S =>
        ((multiplicity x : ℕ) : ℝ≥0∞) • Measure.dirac (x : E))

variable [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The conventional evaluation sigma algebra and the actual vague Borel
sigma algebra coincide on the stated lcsc Borel domain. This is a theorem, not a
replacement of the existing measurable-space definition. -/
theorem pointMeasure_borel_eq_evaluation :
    borel (PointMeasure E) = pointMeasureEvaluationMeasurableSpace E := by
  apply le_antisymm
  · let K := CompactExhaustion.choice E
    have h : @Measurable (PointMeasure E) (PointMeasure E)
        (pointMeasureEvaluationMeasurableSpace E) (borel (PointMeasure E)) id := by
      let _ : SecondCountableTopology (PointMeasure E) := (pointMeasure_vague_metrizable_secondCountable E).2
      let _ : MeasurableSpace (PointMeasure E) := pointMeasureEvaluationMeasurableSpace E
      let eval := fun (ξ : PointMeasure E) (W : RelCompactBorelWindow E) => ξ.toMeasure W.carrier
      have hEvalMap : Measurable eval := measurable_iff_comap_le.mpr le_rfl
      have hEval (W : RelCompactBorelWindow E) : Measurable (fun ξ : PointMeasure E => ξ.toMeasure W.carrier) :=
        (measurable_pi_apply W).comp hEvalMap
      have hMeasure : Measurable (fun ξ : PointMeasure E => ξ.toMeasure) := by
        apply Measure.measurable_of_measurable_coe
        intro A hA
        let W (n : ℕ) : RelCompactBorelWindow E := ⟨A ∩ K n,
          hA.inter (K.isCompact n).measurableSet,
          (K.isCompact n).of_isClosed_subset isClosed_closure
            (closure_minimal inter_subset_right (K.isCompact n).isClosed)⟩
        have hRep (ξ : PointMeasure E) : ξ.toMeasure A = ⨆ n : ℕ, ξ.toMeasure (W n).carrier := by
          have hmono : Monotone (fun n => (W n).carrier) := by
            intro n m hnm x hx
            exact ⟨hx.1, K.subset hnm hx.2⟩
          rw [← Monotone.measure_iUnion hmono]
          change ξ.toMeasure A = ξ.toMeasure (⋃ n, A ∩ K n)
          rw [← inter_iUnion, K.iUnion_eq, inter_univ]
        simp_rw [hRep]
        exact Measurable.iSup (fun n => hEval (W n))
      apply CountReconstruction.pointMeasure_measurable_of_integrals id
      intro f
      let κ : ProbabilityTheory.Kernel (PointMeasure E) E := ⟨fun ξ => ξ.toMeasure,hMeasure⟩
      exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp h
  · apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro W
    have h := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (pointMeasure_vague_count_measurable W)
    simpa only [Function.comp_def, ← PointMeasure.count_spec] using h

/-- Second countability and local finiteness give the countable atomic
representation with positive integer multiplicities. -/
theorem pointMeasure_hasAtomicCountingRepresentation (ξ : PointMeasure E) :
    HasAtomicCountingRepresentation E ξ := by
  classical
  let S := ξ.toMeasure.support
  let K := CompactExhaustion.choice E
  have hK (n : ℕ) : (K n ∩ S).Finite :=
    pointMeasure_finite_atoms_of_measure_lt_top ξ (K.isCompact n).measure_lt_top
  have hUnion : S = ⋃ n : ℕ, K n ∩ S := by
    rw [← iUnion_inter, K.iUnion_eq, univ_inter]
  have hc : S.Countable := hUnion ▸ countable_iUnion (fun n => (hK n).countable)
  let _ : Countable S := hc.to_subtype
  choose m hm using fun x : S => pointMeasure_singleton_nat ξ (x : E)
  refine ⟨S,hc,m,?_,fun J hJ => pointMeasure_finite_atoms_of_measure_lt_top ξ hJ.measure_lt_top,?_⟩
  · intro x
    have hx := (pointMeasure_mem_support_iff ξ (x : E)).mp x.property
    rw [hm x] at hx
    exact Nat.pos_of_ne_zero (by simpa using hx)
  · apply Measure.ext
    intro B hB
    rw [Measure.sum_apply _ hB]
    have he : ξ.toMeasure B = ξ.toMeasure (B ∩ S) := by
      apply measure_congr
      filter_upwards [Measure.support_mem_ae (μ := ξ.toMeasure)] with x hx
      apply propext
      exact ⟨fun h => ⟨h,hx⟩, And.left⟩
    let A (x : S) : Set E := if (x : E) ∈ B then {(x : E)} else ∅
    have hCover : B ∩ S = ⋃ x : S, A x := by
      ext z
      simp only [mem_inter_iff, mem_iUnion]
      constructor
      · intro hz
        exact ⟨⟨z,hz.2⟩, by simp [A,hz.1]⟩
      · rintro ⟨x,hx⟩
        by_cases h : (x : E) ∈ B
        · have hz : z = (x : E) := by simpa [A,h] using hx
          rw [hz]
          exact ⟨h,x.property⟩
        · simp [A,h] at hx
    have hd : Pairwise (Function.onFun Disjoint A) := by
      intro x y hxy
      change Disjoint (A x) (A y)
      by_cases hx : (x : E) ∈ B <;> by_cases hy : (y : E) ∈ B
      · simpa [A,hx,hy] using disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
      · simp [A,hx,hy]
      · simp [A,hx,hy]
      · simp [A,hx,hy]
    have hA (x : S) : MeasurableSet (A x) := by
      by_cases hx : (x : E) ∈ B <;> simp [A,hx]
    rw [he,hCover,measure_iUnion hd hA]
    apply tsum_congr
    intro x
    by_cases hx : (x : E) ∈ B
    · simp [A,hx,hm x,Measure.smul_apply, Measure.dirac_apply' _ hB,Set.indicator_of_mem]
    · simp [A,hx,Measure.smul_apply, Measure.dirac_apply' _ hB,Set.indicator_of_notMem]

/-- Relative compactness of the count windows can be replaced by finite
intensity, by compact exhaustion and continuity of the joint Poisson law. -/
theorem poissonPointProcessLaw_allFinite_iff_relCompact
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) :
    IsPoissonPointProcessLawAllFinite E ν Q ↔ IsPoissonPointProcessLaw E ν Q := by
  constructor
  · intro hQ d B hB
    let W : Fin d → FiniteIntensityBorelWindow E ν := fun i =>
      ⟨(B i).carrier, (B i).measurableSet,
        (measure_mono subset_closure).trans_lt (B i).compactClosure.measure_lt_top⟩
    have h := hQ d W hB
    let cast : (Fin d → ℕ) → Fin d → ℝ≥0∞ := fun k i => k i
    let back : (Fin d → ℝ≥0∞) → Fin d → ℕ := fun y i => ⌊(y i).toReal⌋₊
    have hCast : Measurable cast := Measurable.of_eval fun i =>
      (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp (measurable_pi_apply i)
    have hBack : Measurable back := Measurable.of_eval fun i =>
      Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply i))
    have hInv : back ∘ cast = id := by
      funext k i
      simp [back,cast]
    have hBackLaw : HasLaw back (productPoissonMeasure (windowRates E ν B))
        ((productPoissonMeasure (windowRates E ν B)).map cast) :=
      ⟨hBack.aemeasurable, by rw [Measure.map_map hBack hCast,hInv,Measure.map_id]⟩
    have he : (fun ξ : PointMeasure E => back (fun i => ξ.toMeasure (W i).carrier)) =
        windowCountVector E B := by
      funext ξ i
      change ⌊(ξ.toMeasure (B i).carrier).toReal⌋₊ = ξ.count E (B i)
      rw [PointMeasure.count_spec]
      simp
    rw [← he]
    exact hBackLaw.fun_comp h
  · intro hQ d B hB
    let K := CompactExhaustion.choice E
    let W (n : ℕ) (i : Fin d) : RelCompactBorelWindow E :=
      ⟨(B i).carrier ∩ K n, (B i).measurableSet.inter (K.isCompact n).measurableSet,
        (K.isCompact n).of_isClosed_subset isClosed_closure
          ((closure_minimal inter_subset_right (K.isCompact n).isClosed))⟩
    have hDis (n : ℕ) : DisjointWindows E (W n) := by
      intro i j hij
      exact (hB hij).mono inter_subset_left inter_subset_left
    have hWlim (μ : Measure E) (i : Fin d) :
        Tendsto (fun n => μ (W n i).carrier) atTop (𝓝 (μ (B i).carrier)) := by
      have hMono : Monotone (fun n => (W n i).carrier) := by
        intro a b hab x hx
        exact ⟨hx.1,K.subset hab hx.2⟩
      have hUnion : (⋃ n : ℕ, (W n i).carrier) = (B i).carrier := by
        change (⋃ n : ℕ, (B i).carrier ∩ K n) = (B i).carrier
        rw [← inter_iUnion, K.iUnion_eq, inter_univ]
      exact (congrArg μ hUnion) ▸ tendsto_measure_iUnion_atTop (μ := μ) hMono
    let r (i : Fin d) := (ν (B i).carrier).toNNReal
    let rN (n : ℕ) := windowRates E ν (W n)
    let cast : (Fin d → ℕ) → Fin d → ℝ≥0∞ := fun k i => k i
    have hCast : Continuous cast := continuous_pi fun i =>
      (continuous_of_discreteTopology : Continuous (fun k : ℕ => (k : ℝ≥0∞))).comp (continuous_apply i)
    let N (ξ : PointMeasure E) (i : Fin d) := ξ.toMeasure (B i).carrier
    let Nn (n : ℕ) (ξ : PointMeasure E) := cast (windowCountVector E (W n) ξ)
    have hNn (n : ℕ) : AEMeasurable (Nn n) (Q : Measure _) :=
      hCast.measurable.comp_aemeasurable (hQ d (W n) (hDis n)).aemeasurable
    have hlim (ξ : PointMeasure E) : Tendsto (fun n => Nn n ξ) atTop (𝓝 (N ξ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact (hWlim ξ.toMeasure i).congr' (Eventually.of_forall fun n => ξ.count_spec E (W n i))
    have hN : AEMeasurable N (Q : Measure _) :=
      aemeasurable_of_tendsto_metrizable_ae' hNn (Eventually.of_forall hlim)
    refine ⟨hN,?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hLeft : Tendsto (fun n => ∫ ξ : PointMeasure E, f (Nn n ξ) ∂(Q : Measure _)) atTop
        (𝓝 (∫ ξ : PointMeasure E, f (N ξ) ∂(Q : Measure _))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n
        exact (f.continuous.measurable.comp_aemeasurable (hNn n)).aestronglyMeasurable
      · exact integrable_const ‖f‖
      · intro n
        exact Eventually.of_forall fun ξ => f.norm_coe_le_norm (Nn n ξ)
      · exact Eventually.of_forall fun ξ => (f.continuous.tendsto (N ξ)).comp (hlim ξ)
    let fN : BoundedContinuousFunction (Fin d → ℕ) ℝ := f.compContinuous ⟨cast,hCast⟩
    have hRates (i : Fin d) : Tendsto (fun n => rN n i) atTop (𝓝 (r i)) :=
      (ENNReal.tendsto_toNNReal (B i).finiteIntensity.ne).comp (hWlim ν i)
    have hRight := product_poisson_law_tendsto rN r hRates fN
    have heq (n : ℕ) : (∫ ξ : PointMeasure E, f (Nn n ξ) ∂(Q : Measure _)) =
        ∫ k : Fin d → ℕ, fN k ∂productPoissonMeasure (rN n) :=
      (hQ d (W n) (hDis n)).integral_comp fN.continuous.aestronglyMeasurable
    have hr : Tendsto (fun n => ∫ ξ : PointMeasure E, f (Nn n ξ) ∂(Q : Measure _)) atTop
        (𝓝 (∫ k : Fin d → ℕ, f (cast k) ∂productPoissonMeasure r)) :=
      hRight.congr' (Eventually.of_forall fun n => (heq n).symm)
    calc
      _ = ∫ ξ : PointMeasure E, f (N ξ) ∂(Q : Measure _) :=
        integral_map hN f.continuous.aestronglyMeasurable
      _ = ∫ k : Fin d → ℕ, f (cast k) ∂productPoissonMeasure r := tendsto_nhds_unique hLeft hr
      _ = _ := (integral_map hCast.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm

/-- The actual vague topology has a compatible metric, chosen from the proved
metrizability theorem; this definition supplies no new topology or convergence law. -/
def PointMeasureVagueInProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Ξ : ℕ → Ω → PointMeasure E) (Ζ : Ω → PointMeasure E) : Prop :=
  letI : MetrizableSpace (PointMeasure E) :=
    (pointMeasure_vague_metrizable_secondCountable E).1
  letI : MetricSpace (PointMeasure E) := TopologicalSpace.metrizableSpaceMetric _
  TendstoInMeasure μ Ξ atTop Ζ


end WP.Probability
