import Papers.WP.Proof.Probability.V5PointMeasureStatements
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Papers.WP.Proof.Probability.FinitePoissonPointMeasure

noncomputable section
set_option autoImplicit false
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal _root_.Topology CompactlySupported

variable {E F : Type*}
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E]
  [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
  [LocallyCompactSpace F] [SecondCountableTopology F]

private theorem pointMeasure_nat_of_finite_mass (ξ : PointMeasure E) {B : Set E}
    (hB' : ξ.toMeasure B < ⊤) :
    ∃ n : ℕ, ξ.toMeasure B = n := by
  have hSupp := pointMeasure_finite_atoms_of_measure_lt_top ξ hB'
  have he : ξ.toMeasure B = ξ.toMeasure (B ∩ ξ.toMeasure.support) := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae (μ := ξ.toMeasure)] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,And.left⟩
  rw [he]
  exact ξ.integerOnRelCompact _ hSupp.isClosed.measurableSet
    (by rw [hSupp.isClosed.closure_eq]; exact hSupp.isCompact)

/-- Push forward a genuine count measure when the preimage of every compact
window has finite count. The value is empty on the exceptional inputs. -/
def borelPointMeasureMap (β : E → F) (hβ : Measurable β) (ξ : PointMeasure E) :
    PointMeasure F := by
  classical
  let K := CompactExhaustion.choice F
  let G := {ξ : PointMeasure E | ∀ n, ξ.toMeasure (β ⁻¹' K n) < ⊤}
  let goodMap (hξ : ξ ∈ G) : PointMeasure F := by
    let μ := Measure.map β ξ.toMeasure
    have hfin (B : Set F) (hB : IsCompact B) : μ B < ⊤ := by
      obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hB
      apply (measure_mono hn).trans_lt
      rw [Measure.map_apply hβ (K.isCompact n).measurableSet]
      exact hξ n
    let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
    let : MetrizableSpace F := metrizableSpace_of_t3_secondCountable F
    refine ⟨μ,inferInstance,inferInstance,?_⟩
    intro B hB hBc
    have hfin' : ξ.toMeasure (β ⁻¹' B) < ⊤ := by
      rw [←Measure.map_apply hβ hB]
      exact (measure_mono subset_closure).trans_lt (hfin _ hBc)
    rw [show μ B = ξ.toMeasure (β ⁻¹' B) from Measure.map_apply hβ hB]
    exact pointMeasure_nat_of_finite_mass ξ hfin'
  exact if h : ξ ∈ G then goodMap h else emptyPointMeasure

theorem borelPointMeasureMap_toMeasure (β : E → F) (hβ : Measurable β)
    (ξ : PointMeasure E)
    (h : ∀ K : Set F, IsCompact K → ξ.toMeasure (β ⁻¹' K) < ⊤) :
    (borelPointMeasureMap β hβ ξ).toMeasure = Measure.map β ξ.toMeasure := by
  classical
  have hK (n : ℕ) : ξ.toMeasure (β ⁻¹' (CompactExhaustion.choice F) n) < ⊤ :=
    h _ ((CompactExhaustion.choice F).isCompact n)
  have hK' : ξ ∈ {ζ | ∀ n, (ζ : PointMeasure E).toMeasure (β ⁻¹' (CompactExhaustion.choice F) n) < ⊤} := hK
  rw [borelPointMeasureMap, dite_eq_left hK']

theorem measurable_borelPointMeasureMap (β : E → F) (hβ : Measurable β) :
    Measurable (borelPointMeasureMap β hβ) := by
  classical
  let K := CompactExhaustion.choice F
  let G := {ξ : PointMeasure E | ∀ n, ξ.toMeasure (β ⁻¹' K n) < ⊤}
  have hG : MeasurableSet G := by
    have he : G = ⋂ n, {ξ : PointMeasure E | ξ.toMeasure (β ⁻¹' K n) < ⊤} := by
      ext ξ
      simp only [G, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      (pointMeasure_borel_eval_measurable (hβ (K.isCompact n).measurableSet)) measurable_const
  let : SecondCountableTopology (PointMeasure F) :=
    (pointMeasure_vague_metrizable_secondCountable F).2
  apply CountReconstruction.pointMeasure_measurable_of_integrals
  intro f
  have he : (fun ξ => ∫ x, f x ∂(borelPointMeasureMap β hβ ξ).toMeasure) =
      G.piecewise (fun ξ => ∫ x, f (β x) ∂ξ.toMeasure) (fun _ => 0) := by
    funext ξ
    by_cases hξ : ξ ∈ G
    · rw [piecewise_eq_of_mem G _ _ hξ]
      have hfinite (B : Set F) (hB : IsCompact B) : ξ.toMeasure (β ⁻¹' B) < ⊤ := by
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hB
        exact (measure_mono (preimage_mono hn)).trans_lt (hξ n)
      rw [borelPointMeasureMap_toMeasure β hβ ξ hfinite]
      exact integral_map hβ.aemeasurable f.continuous.measurable.aestronglyMeasurable
    · simp [borelPointMeasureMap, hξ, G, K, emptyPointMeasure]
  rw [he]
  exact (pointMeasure_integral_measurable (f.continuous.measurable.comp hβ)).piecewise
    hG measurable_const

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
private theorem allFinite_count_lt_top_ae {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {Q : ProbabilityMeasure (PointMeasure E)} (hQ : IsPoissonPointProcessLawAllFinite E ν Q)
    (W : FiniteIntensityBorelWindow E ν) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure W.carrier < ⊤ := by
  let B : Fin 1 → FiniteIntensityBorelWindow E ν := fun _ => W
  have h := hQ 1 B (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  let p (z : Fin 1 → ℝ≥0∞) : Prop := z 0 < ⊤
  have hp : MeasurableSet {z | p z} := measurableSet_lt (measurable_pi_apply 0) measurable_const
  apply (h.ae_iff (measurableSet_setOfPred.mp hp)).mpr
  apply (ae_map_iff (Measurable.of_eval fun i =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_pi_apply i)).aemeasurable hp).mpr
  exact Filter.Eventually.of_forall fun _ => ENNReal.natCast_lt_top _

/-- The pushforward of the original random counting measure along a measurable
map, with a measurable empty value on the exceptional locally infinite inputs. -/
theorem poisson_mapping_allFinite
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E))
    (hQ : IsPoissonPointProcessLawAllFinite E ν Q)
    (β : E → F) (hβ : Measurable β) [IsFiniteMeasureOnCompacts (Measure.map β ν)] :
    ∃ T : PointMeasure E → PointMeasure F, ∃ R : ProbabilityMeasure (PointMeasure F),
      Measurable T ∧ HasLaw T R Q ∧
      (∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), (T ξ).toMeasure = Measure.map β ξ.toMeasure) ∧
      IsPoissonPointProcessLawAllFinite F (Measure.map β ν) R := by
  classical
  let K := CompactExhaustion.choice F
  let G := {ξ : PointMeasure E | ∀ n, ξ.toMeasure (β ⁻¹' K n) < ⊤}
  have hGa : ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ ∈ G := by
    apply ae_all_iff.mpr
    intro n
    have hn : MeasurableSet (K n) := (K.isCompact n).measurableSet
    have ht : ν (β ⁻¹' K n) < ⊤ := by
      rw [← Measure.map_apply hβ hn]
      exact (K.isCompact n).measure_lt_top
    exact allFinite_count_lt_top_ae hQ ⟨β ⁻¹' K n,hβ hn,ht⟩
  let T := borelPointMeasureMap β hβ
  have hT : Measurable T := measurable_borelPointMeasureMap β hβ
  have hMap : ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
      (T ξ).toMeasure = Measure.map β ξ.toMeasure := by
    filter_upwards [hGa] with ξ hξ
    apply borelPointMeasureMap_toMeasure β hβ ξ
    intro B hB
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hB
    exact (measure_mono (preimage_mono hn)).trans_lt (hξ n)
  let R := Q.map T
  have hLaw : HasLaw T R Q := ⟨hT.aemeasurable,(Q.toMeasure_map).symm⟩
  refine ⟨T,R,hT,hLaw,hMap,?_⟩
  intro d B hd
  let C (i : Fin d) : FiniteIntensityBorelWindow E ν := ⟨β ⁻¹' (B i).carrier,
    hβ (B i).measurableSet, by
      rw [←Measure.map_apply hβ (B i).measurableSet]
      exact (B i).finiteIntensity⟩
  have hC : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) :=
    fun i j hij => (hd hij).preimage β
  have hr (i : Fin d) : ν (C i).carrier = Measure.map β ν (B i).carrier :=
    (Measure.map_apply hβ (B i).measurableSet).symm
  have hCounts := hQ d C hC
  have hh : (fun ξ i => (T ξ).toMeasure (B i).carrier) =ᵐ[(Q : Measure (PointMeasure E))]
      (fun ξ i => ξ.toMeasure (C i).carrier) := by
    filter_upwards [hMap] with ξ hξ
    funext i
    rw [hξ,Measure.map_apply hβ (B i).measurableSet]
  have hR : Measurable (fun (ξ : PointMeasure F) i => ξ.toMeasure (B i).carrier) :=
    Measurable.of_eval fun i => pointMeasure_borel_eval_measurable (B i).measurableSet
  refine ⟨hR.aemeasurable,?_⟩
  rw [←hLaw.map_eq,Measure.map_map hR hT]
  change (Q : Measure (PointMeasure E)).map (fun ξ i => (T ξ).toMeasure (B i).carrier) = _
  rw [Measure.map_congr hh,hCounts.map_eq]
  simp only [hr]

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
/-- The void probability on any Borel set of finite intensity. -/
theorem allFinite_poisson_void_probability
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E))
    (hQ : IsPoissonPointProcessLawAllFinite E ν Q)
    (B : Set E) (hB : MeasurableSet B) (hB' : ν B < ⊤) :
    (Q : Measure (PointMeasure E)) {ξ | ξ.toMeasure B = 0} =
      ENNReal.ofReal (Real.exp (-(ν B).toReal)) := by
  let W : Fin 1 → FiniteIntensityBorelWindow E ν := fun _ => ⟨B,hB,hB'⟩
  let rate : Fin 1 → NNReal := fun _ => (ν B).toNNReal
  let cast : (Fin 1 → ℕ) → Fin 1 → ℝ≥0∞ := fun k i => k i
  have hLaw := hQ 1 W (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  let Z : Set (Fin 1 → ℝ≥0∞) := {z | z 0 = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hcast : Measurable cast := Measurable.of_eval fun i =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_pi_apply i)
  have he := congrArg (fun μ : Measure (Fin 1 → ℝ≥0∞) => μ Z) hLaw.map_eq
  change ((Q : Measure (PointMeasure E)).map
    (fun ξ i => ξ.toMeasure (W i).carrier)) Z = ((productPoissonMeasure rate).map cast) Z at he
  rw [Measure.map_apply_of_aemeasurable hLaw.aemeasurable hZ,Measure.map_apply hcast hZ] at he
  have hpre : cast ⁻¹' Z = (fun k : Fin 1 → ℕ => k 0) ⁻¹' {0} := by
    ext k
    simp [Z,cast]
  have hEval := (measurePreserving_eval (fun i : Fin 1 => poissonMeasure (rate i)) 0)
    |>.measure_preimage (measurableSet_singleton 0).nullMeasurableSet
  change productPoissonMeasure rate ((fun k : Fin 1 → ℕ => k 0) ⁻¹' {0}) =
    poissonMeasure (rate 0) {0} at hEval
  change (Q : Measure (PointMeasure E)) {ξ | ξ.toMeasure B = 0} =
    productPoissonMeasure rate (cast ⁻¹' Z) at he
  rw [he,hpre,hEval,poissonMeasure_singleton]
  simp [rate]
  rfl

end WP.Probability
