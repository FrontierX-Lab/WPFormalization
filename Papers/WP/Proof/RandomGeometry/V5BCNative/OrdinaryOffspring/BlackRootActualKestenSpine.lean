import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftJointProbability

/-! Iteration of the actual original first black cut, with the full root
and finite-side decorations and the unmodified continuing trajectory. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common RootCone SourceTail FixedCutProduct FirstRecordExact
open WP.V5.Brownian.BC.Geometry

private def originalRecordAt (h : ℕ) (ω : Trajectory) : CutRecord × Trajectory :=
  (recordMk h (takePrefix (h+1) ω),shiftBy (h+1) ω)

/-- The literal first-cut record and original full continuing trajectory
at the same measurable first-cut time. The source has a first cut a.e. -/
def originalFirstCutReadout (ω : Trajectory) : CutRecord × Trajectory := by
  classical
  exact if h : ∃ n, ω ∈ earliestCutEvent n then originalRecordAt (Nat.find h) ω
    else originalRecordAt 0 ω

theorem originalFirstCutReadout_of_earliest (ω : Trajectory) (n : ℕ)
    (hω : ω ∈ earliestCutEvent n) :
    originalFirstCutReadout ω = originalRecordAt n ω := by
  classical
  let h : ∃ i, ω ∈ earliestCutEvent i := ⟨n,hω⟩
  unfold originalFirstCutReadout
  rw [dite_eq_left h]
  have hn : Nat.find h = n := by
    by_contra hne
    exact Set.disjoint_left.mp (earliestCutEvent_pairwise hne) (Nat.find_spec h) hω
  rw [hn]

theorem measurable_originalFirstCutReadout : Measurable originalFirstCutReadout := by
  classical
  intro U hU
  have he : originalFirstCutReadout ⁻¹' U =
      (⋃ n, earliestCutEvent n ∩ originalRecordAt n ⁻¹' U) ∪
        ((⋃ n, earliestCutEvent n)ᶜ ∩ originalRecordAt 0 ⁻¹' U) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_compl_iff]
    by_cases h : ∃ n, ω ∈ earliestCutEvent n
    · obtain ⟨n,hn⟩ := h
      constructor
      · intro hU
        exact Or.inl ⟨n,hn,(originalFirstCutReadout_of_earliest ω n hn) ▸ hU⟩
      · rintro (⟨j,hj,hU⟩ | ⟨hNone,_⟩)
        · rwa [originalFirstCutReadout_of_earliest ω j hj]
        · exact (hNone ⟨n,hn⟩).elim
    · have h0 : originalFirstCutReadout ω = originalRecordAt 0 ω := by
        unfold originalFirstCutReadout
        rw [dite_eq_right h]
      rw [h0]
      exact ⟨fun hU => Or.inr ⟨h,hU⟩,fun hU => hU.elim
        (fun ⟨j,hj,_⟩ => (h ⟨j,hj⟩).elim) And.right⟩
  rw [he]
  exact (MeasurableSet.iUnion fun n =>
    (measurableSet_earliestCutEvent n).inter (measurable_recordAt n hU)).union
      ((MeasurableSet.iUnion measurableSet_earliestCutEvent).compl.inter (measurable_recordAt 0 hU))

/-- The original recorded cut law is the pushforward under the actual
measurable stopped readout of the entire unmodified original trajectory. -/
theorem recordedCutLaw_eq_map_originalFirstCutReadout (θ : SpineType) (T : ClassicalSpineSource θ) :
    recordedCutLaw θ T = (sourceTrajectoryLaw θ T).map originalFirstCutReadout := by
  rw [source_eq_sum_earliest_restrictions θ T,
    Measure.map_sum measurable_originalFirstCutReadout.aemeasurable,recordedCutLaw]
  apply congrArg Measure.sum
  funext h
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_earliestCutEvent h)] with ω hω
  exact (originalFirstCutReadout_of_earliest ω h hω).symm

/-- The actual original marked black root with its full original finite
side forest, indexed by true geometric boundary addresses. -/
abbrev OriginalBlackKestenDecoration := BlackMutantRootSeed × (List Bool → Option AngleTree)

/-- One literal black continuation step on the whole original trajectory. -/
def originalBlackKestenStep (ω : Trajectory) : OriginalBlackKestenDecoration × Trajectory :=
  Prod.map (fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)) id (originalFirstCutReadout ω)

theorem measurable_originalBlackKestenStep : Measurable originalBlackKestenStep :=
  ((measurable_blackMutantAtFirstCut.prodMk (Measurable.of_eval measurable_blackSiblingAtFirstCut)).prodMap
    measurable_id).comp measurable_originalFirstCutReadout

/-- The genuine first-cut output from the original native probability
has the entire literal marked root, independent critical finite sides,
and a fresh original continuing half-type trajectory. -/
theorem sourceTrajectoryLaw_map_originalBlackKestenStep (S : SourceFamily)
    (T : ClassicalSpineSource halfType) :
    (sourceTrajectoryLaw halfType T).map originalBlackKestenStep =
      originalBlackKestenRootAndSides.prod (sourceTrajectoryLaw halfType (S halfType)) := by
  let F : CutRecord → OriginalBlackKestenDecoration :=
    fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)
  have hF : Measurable F := measurable_blackMutantAtFirstCut.prodMk
    (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  change (sourceTrajectoryLaw halfType T).map (Prod.map F id ∘ originalFirstCutReadout) = _
  rw [← Measure.map_map (hF.prodMap measurable_id) measurable_originalFirstCutReadout,
    ← recordedCutLaw_eq_map_originalFirstCutReadout]
  exact original_black_Kesten_first_step S T

/-- The first (n) actual consecutive marked root and finite-forest decorations. -/
def OriginalBlackKestenPrefix : ℕ → Type
  | 0 => Unit
  | n + 1 => OriginalBlackKestenDecoration × OriginalBlackKestenPrefix n

instance originalBlackKestenPrefixMeasurable (n : ℕ) :
    MeasurableSpace (OriginalBlackKestenPrefix n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ n ih =>
    let prefixMeasurable : MeasurableSpace (OriginalBlackKestenPrefix n) := ih
    exact inferInstanceAs (MeasurableSpace (OriginalBlackKestenDecoration × OriginalBlackKestenPrefix n))

/-- The ordinary independent Kesten distribution on the first (n) blocks. -/
def originalBlackKestenPrefixMeasure : (n : ℕ) → Measure (OriginalBlackKestenPrefix n)
  | 0 => Measure.dirac ()
  | n + 1 => originalBlackKestenRootAndSides.prod (originalBlackKestenPrefixMeasure n)

/-- Repeatedly apply the true original first cut to the previous whole
original continuing child, retaining every finite tree at every step. -/
def originalBlackKestenPrefixReadout : (n : ℕ) → Trajectory → OriginalBlackKestenPrefix n × Trajectory
  | 0, ω => ((),ω)
  | n + 1, ω =>
    let root := originalBlackKestenStep ω
    let rest := originalBlackKestenPrefixReadout n root.2
    ((root.1,rest.1),rest.2)

theorem measurable_originalBlackKestenPrefixReadout (n : ℕ) :
    Measurable (originalBlackKestenPrefixReadout n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih =>
    let assoc : (OriginalBlackKestenDecoration × OriginalBlackKestenPrefix n) × Trajectory ≃ᵐ
        OriginalBlackKestenDecoration × (OriginalBlackKestenPrefix n × Trajectory) :=
      MeasurableEquiv.prodAssoc
    exact assoc.symm.measurable.comp
      ((measurable_id.prodMap ih).comp measurable_originalBlackKestenStep)

/-- Every finite product of original decorated Kesten steps is a probability measure. -/
theorem originalBlackKestenPrefixMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (originalBlackKestenPrefixMeasure n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  | succ n ih =>
    let hBlock : IsProbabilityMeasure originalBlackKestenRootAndSides := originalBlackKestenRootAndSides_probability
    let hPrefix : IsProbabilityMeasure (originalBlackKestenPrefixMeasure n) := ih
    change IsProbabilityMeasure (originalBlackKestenRootAndSides.prod (originalBlackKestenPrefixMeasure n))
    infer_instance

/-- The first (n) genuine original decorated black spine positions
have the ordinary independent Kesten law, with the full remaining
original trajectory independent and still of the same half type. -/
theorem sourceTrajectoryLaw_map_originalBlackKestenPrefixReadout (S : SourceFamily) (n : ℕ) :
    (sourceTrajectoryLaw halfType (S halfType)).map (originalBlackKestenPrefixReadout n) =
      (originalBlackKestenPrefixMeasure n).prod (sourceTrajectoryLaw halfType (S halfType)) := by
  let ν := sourceTrajectoryLaw halfType (S halfType)
  let hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  let hK : IsProbabilityMeasure originalBlackKestenRootAndSides := originalBlackKestenRootAndSides_probability
  induction n with
  | zero =>
    change ν.map (fun ω => ((),ω)) = (Measure.dirac ()).prod ν
    rw [Measure.dirac_prod]
  | succ n ih =>
    let p := originalBlackKestenPrefixMeasure n
    let hp : IsProbabilityMeasure p := originalBlackKestenPrefixMeasure_probability n
    let assoc : (OriginalBlackKestenDecoration × OriginalBlackKestenPrefix n) × Trajectory ≃ᵐ
        OriginalBlackKestenDecoration × (OriginalBlackKestenPrefix n × Trajectory) :=
      MeasurableEquiv.prodAssoc
    let select := Prod.map (id : OriginalBlackKestenDecoration → OriginalBlackKestenDecoration)
      (originalBlackKestenPrefixReadout n)
    have hSelect : Measurable select := measurable_id.prodMap (measurable_originalBlackKestenPrefixReadout n)
    have hAssoc : MeasurePreserving assoc
        ((originalBlackKestenRootAndSides.prod p).prod ν) (originalBlackKestenRootAndSides.prod (p.prod ν)) :=
      measurePreserving_prodAssoc originalBlackKestenRootAndSides p ν
    have hStep : ν.map originalBlackKestenStep = originalBlackKestenRootAndSides.prod ν :=
      sourceTrajectoryLaw_map_originalBlackKestenStep S (S halfType)
    have hIH : ν.map (originalBlackKestenPrefixReadout n) = p.prod ν := ih
    change ν.map (assoc.symm ∘ select ∘ originalBlackKestenStep) =
      (originalBlackKestenRootAndSides.prod p).prod ν
    rw [← Measure.map_map assoc.symm.measurable (hSelect.comp measurable_originalBlackKestenStep),
      ← Measure.map_map hSelect measurable_originalBlackKestenStep,hStep,
      ← Measure.map_prod_map originalBlackKestenRootAndSides ν measurable_id (measurable_originalBlackKestenPrefixReadout n),
      Measure.map_id,hIH, (hAssoc.symm assoc).map_eq]

/-- The exact ordinary offspring size-biased atom at the original
first black cut, with its literal original black-port count. -/
theorem original_black_cut_offspring_atom (k : ℕ) :
    ((cutRecordMeasure halfType).map (fun q => blackPorts (blackMutantAtFirstCut q).1 - 1)) {k} =
      (k : ℝ≥0∞) * rawOffspringWeight k := by
  let f (d : BlackMutantRootSeed) := blackPorts d.1 - 1
  have hf : Measurable f := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    exact measurable_const (a := blackPorts p - 1)
  change ((cutRecordMeasure halfType).map (f ∘ blackMutantAtFirstCut)) {k} = _
  rw [← Measure.map_map hf measurable_blackMutantAtFirstCut,
    blackMutantAtFirstCut_eq_blackMutantRootMeasure,blackMutantRootMeasure_offspring_atom]

/-- The published ordinary offspring law has mean one, recovered from
the actual normalized original first black cut. -/
theorem original_ordinary_offspring_mean_one :
    (∑' k : ℕ, (k : ℝ≥0∞) * rawOffspringWeight k) = 1 :=
  blackMutantRootMeasure_mass.symm.trans original_blackMutantRootMeasure_probability.measure_univ

/-- The complete actual marked-root and independent finite-side kernel
has the same original angular Kesten root marginal. -/
theorem originalBlackKestenRootAndSides_map_fst :
    originalBlackKestenRootAndSides.map Prod.fst = blackMutantRootMeasure := by
  let f : CutRecord → OriginalBlackKestenDecoration :=
    fun q => (blackMutantAtFirstCut q,blackSiblingAtFirstCut q)
  have hf : Measurable f := measurable_blackMutantAtFirstCut.prodMk
    (Measurable.of_eval measurable_blackSiblingAtFirstCut)
  rw [← original_black_root_and_sides_eq_KestenRootAndSides, Measure.map_map measurable_fst hf]
  exact blackMutantAtFirstCut_eq_blackMutantRootMeasure

end WP.V5.Brownian.BC.OrdinaryOffspring
