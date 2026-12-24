import Papers.WP.Proof.Probability.V5RadonSeparable
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

/-! Actual locally finite signed Radon formal differences. Equality is equality
of every C_c integral difference, so no infinity-minus-infinity is evaluated.
This construction does not pretend that the full signed vague topology is metrizable.
Identification with a conventional local signed measure is a separate bridge.
-/
noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter UniformSpace TopologicalSpace
open scoped Topology CompactlySupported Uniformity ENNReal SetRel

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

private theorem comap_uniform_probability_iff {A J : Type*}
    (e : A → J → ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X Y : (n : ℕ) → Ω n → A) :
    (∀ V ∈ (UniformSpace.comap e (inferInstance : UniformSpace (J → ℝ))).uniformity,
      Tendsto (fun n => P n {ω | (X n ω, Y n ω) ∉ V}) atTop (𝓝 0)) ↔
    ∀ j ε, 0 < ε → Tendsto
      (fun n => P n {ω | ε ≤ dist (e (X n ω) j) (e (Y n ω) j)}) atTop (𝓝 0) := by
  let F : Filter (A × A) :=
    { sets := {V | Tendsto (fun n => P n {ω | (X n ω, Y n ω) ∉ V}) atTop (𝓝 0)}
      univ_sets := by simp
      sets_of_superset := by
        intro V W hV hVW
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV (fun _ => bot_le)
          (fun n => measure_mono fun _ hw hv => hw (hVW hv))
      inter_sets := by
        intro V W hV hW
        have hS := hV.add hW
        rw [zero_add] at hS
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
          (fun _ => bot_le) ?_
        intro n
        exact (measure_mono (fun _ h => not_and_or.mp h)).trans (measure_union_le _ _) }
  change F ≤ Filter.comap (Prod.map e e) (𝓤 (J → ℝ)) ↔ _
  simp only [Pi.uniformity, Filter.comap_iInf, Filter.comap_comap, le_iInf_iff]
  constructor
  · intro h j ε hε
    let V : Set (ℝ × ℝ) := {p | dist p.1 p.2 < ε}
    have hV : V ∈ 𝓤 ℝ := Metric.uniformity_basis_dist.mem_of_mem hε
    have hE := (h j) (Filter.preimage_mem_comap hV)
    change Tendsto (fun n => P n {ω | (e (X n ω) j, e (Y n ω) j) ∉ V}) atTop (𝓝 0) at hE
    simpa only [V, Set.mem_ofPred_eq, not_lt] using hE
  · intro h j V hV
    obtain ⟨T,hT,hSub⟩ := Filter.mem_comap.mp hV
    obtain ⟨ε,hε,hεT⟩ := Metric.uniformity_basis_dist.mem_iff.mp hT
    have hE : ((fun p : A × A => (e p.1 j,e p.2 j)) ⁻¹' {q : ℝ × ℝ | dist q.1 q.2 < ε})
        ∈ F := by
      change Tendsto (fun n => P n {ω | ¬ dist (e (X n ω) j) (e (Y n ω) j) < ε}) atTop (𝓝 0)
      simpa only [not_lt] using h j ε hε
    exact F.sets_of_superset hE ((Set.preimage_mono hεT).trans hSub)

private theorem uniform_constant_probability_iff {A : Type*} (u : UniformSpace A)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → A) (y : A) :
    (∀ V ∈ u.uniformity, Tendsto (fun n => P n {ω | (X n ω,y) ∉ V}) atTop (𝓝 0)) ↔
    ∀ V ∈ @nhds A u.toTopologicalSpace y, Tendsto (fun n => P n {ω | X n ω ∉ V}) atTop (𝓝 0) := by
  let : UniformSpace A := u
  rw [nhds_eq_comap_uniformity']
  constructor
  · intro h V hV
    obtain ⟨U,hU,hsub⟩ := Filter.mem_comap.mp hV
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h U hU)
      (fun _ => bot_le) (fun n => measure_mono fun _ hw hv => hw (hsub hv))
  · intro h U hU
    exact h _ (Filter.preimage_mem_comap hU)

private theorem uniform_probability_transport {A Ω : Type*} [Nonempty A] [MeasurableSpace Ω]
    (u v : UniformSpace A) (hTop : u.toTopologicalSpace = v.toTopologicalSpace)
    (hSC : @SecondCountableTopology A u.toTopologicalSpace)
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → A) (Z : Ω → A)
    (hZ : ∀ W, @IsOpen A u.toTopologicalSpace W → NullMeasurableSet (Z ⁻¹' W) P)
    (h : ∀ W ∈ u.uniformity,
      Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ W}) atTop (𝓝 0))
    (U : Set (A × A)) (hU : U ∈ v.uniformity) :
    Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ U}) atTop (𝓝 0) := by
  classical
  let : UniformSpace A := u
  let : SecondCountableTopology A := hSC
  have hLocal (z : A) : ∃ V ∈ u.uniformity,
      IsOpen (UniformSpace.ball z V) ∧ ∀ x y, y ∈ UniformSpace.ball z V →
        (x,y) ∈ V → (x,y) ∈ U := by
    have hTarget : ∃ O : Set A, IsOpen O ∧ z ∈ O ∧ O ×ˢ O ⊆ U := by
      let : UniformSpace A := v
      obtain ⟨W,hW,hOpen,hSymm,hWW⟩ := comp_open_symm_mem_uniformity_sets hU
      let : SetRel.IsSymm W := hSymm
      refine ⟨UniformSpace.ball z W, ?_, mem_ball_self z hW, ?_⟩
      · change @IsOpen A u.toTopologicalSpace _
        rw [hTop]
        exact UniformSpace.isOpen_ball z hOpen
      · intro p hp
        exact hWW (SetRel.prodMk_mem_comp (SetRel.symm W hp.1) hp.2)
    obtain ⟨O,hO,hz,hOU⟩ := hTarget
    obtain ⟨V₀,hV₀,hV₀O⟩ := UniformSpace.mem_nhds_iff.mp (hO.mem_nhds hz)
    obtain ⟨V,hV,hOpen,hSymm,hVV⟩ := comp_open_symm_mem_uniformity_sets hV₀
    let : SetRel.IsSymm V := hSymm
    refine ⟨V,hV,UniformSpace.isOpen_ball z hOpen,?_⟩
    intro x y hy hxy
    apply hOU
    exact ⟨hV₀O (hVV (SetRel.prodMk_mem_comp hy (SetRel.symm V hxy))),
      hV₀O (hVV (SetRel.prodMk_mem_comp hy (refl_mem_uniformity hV)))⟩
  choose V hV hOpen hMove using hLocal
  let W (z : A) := UniformSpace.ball z (V z)
  obtain ⟨c,hCover⟩ := isLindelof_univ.indexed_countable_subcover W hOpen
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self z (hV z)⟩)
  let B (m : ℕ) := ⋂ i ∈ Iic m, (Z ⁻¹' W (c i))ᶜ
  have hB (m : ℕ) : NullMeasurableSet (B m) P :=
    NullMeasurableSet.biInter (to_countable _) fun i _ => (hZ _ (hOpen (c i))).compl
  have hBmono : Antitone B :=
    fun _ _ hmn => biInter_mono (Iic_subset_Iic.mpr hmn) fun _ _ => Subset.rfl
  have hBempty : (⋂ m, B m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover (mem_univ (Z ω)))
    exact (mem_iInter₂.mp (mem_iInter.mp hω i) i (mem_Iic.mpr (Nat.le_refl i))) hi
  have hTail := tendsto_measure_iInter_atTop hB hBmono
    ⟨0, measure_ne_top P (B 0)⟩
  rw [hBempty, measure_empty] at hTail
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp hTail _ hHalf).exists
  let Vfin := ⋂ i ∈ Iic m, V (c i)
  have hVfin : Vfin ∈ u.uniformity :=
    (biInter_mem (finite_Iic m)).mpr fun i _ => hV (c i)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h Vfin hVfin) _ hHalf] with n hn
  calc
    P {ω | (X n ω, Z ω) ∉ U} ≤ P (B m ∪ {ω | (X n ω, Z ω) ∉ Vfin}) := by
      apply measure_mono
      intro ω hω
      by_cases hw : ω ∈ B m
      · exact Or.inl hw
      · refine Or.inr fun hClose => hω ?_
        have hExists : ∃ i ≤ m, Z ω ∈ W (c i) := by
          simpa [B] using hw
        obtain ⟨i,hi,hw⟩ := hExists
        exact hMove (c i) (X n ω) (Z ω) hw (mem_iInter₂.mp hClose i hi)
    _ ≤ P (B m) + P {ω | (X n ω, Z ω) ∉ Vfin} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hm hn
    _ = ε := ENNReal.add_halves ε

private theorem uniform_probability_iff_metric {A Ω : Type*}
    [t : TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SeparableSpace A]
    [Nonempty A] [MeasurableSpace Ω]
    (u : UniformSpace A) (hu : u.toTopologicalSpace = inferInstanceAs (TopologicalSpace A))
    (m : MetricSpace A) (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      inferInstanceAs (TopologicalSpace A))
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → A) (Z : Ω → A)
    (hZ : AEMeasurable Z P) :
    (∀ W ∈ u.uniformity, Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ W}) atTop (𝓝 0)) ↔
      (letI : MetricSpace A := m; TendstoInMeasure P X atTop Z) := by
  let v := m.toPseudoMetricSpace.toUniformSpace
  have hZOpen : ∀ W, IsOpen W → NullMeasurableSet (Z ⁻¹' W) P :=
    fun W hW => hZ.nullMeasurable hW.measurableSet
  have hmSC : @SecondCountableTopology A v.toTopologicalSpace := by
    have hSep : @SeparableSpace A v.toTopologicalSpace := hm.symm ▸
      (inferInstance : @SeparableSpace A t)
    have hCount : v.uniformity.IsCountablyGenerated := by
      let : MetricSpace A := m
      change (𝓤 A).IsCountablyGenerated
      infer_instance
    exact @UniformSpace.secondCountable_of_separable A v hCount hSep
  have huSC : @SecondCountableTopology A u.toTopologicalSpace := (hm.trans hu.symm) ▸ hmSC
  have hMetric :
      (∀ W ∈ v.uniformity, Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ W}) atTop (𝓝 0)) ↔
        (letI : MetricSpace A := m; TendstoInMeasure P X atTop Z) := by
    let : MetricSpace A := m
    rw [tendstoInMeasure_iff_dist]
    constructor
    · intro h ε hε
      simpa only [Set.mem_ofPred_eq, not_lt] using
        h {p : A × A | dist p.1 p.2 < ε} (Metric.uniformity_basis_dist.mem_of_mem hε)
    · intro h W hW
      obtain ⟨ε,hε,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
        (fun _ => bot_le) (fun n => measure_mono fun ω hw => by
          change ε ≤ dist (X n ω) (Z ω)
          exact not_lt.mp (fun he => hw (hsub he)))
  rw [← hMetric]
  constructor
  · intro h W hW
    exact uniform_probability_transport u v (hu.trans hm.symm) huSC P X Z
      (fun S hS => hZOpen S (hu ▸ hS)) h W hW
  · intro h W hW
    exact uniform_probability_transport v u (hm.trans hu.symm) hmSC P X Z
      (fun S hS => hZOpen S (hm ▸ hS)) h W hW

abbrev RadonDifferencePair := LocallyFiniteRadonMeasure E × LocallyFiniteRadonMeasure E

def radonDifferencePairing (p : RadonDifferencePair E) (φ : C_c(E, ℝ)) : ℝ :=
  (∫ x, φ x ∂p.1.toMeasure) - ∫ x, φ x ∂p.2.toMeasure

def radonDifferenceSetoid : Setoid (RadonDifferencePair E) where
  r p q := ∀ φ : C_c(E, ℝ), radonDifferencePairing E p φ = radonDifferencePairing E q φ
  iseqv := ⟨fun _ _ => rfl,
    fun h φ => (h φ).symm,
    fun h₁ h₂ φ => (h₁ φ).trans (h₂ φ)⟩

abbrev LocallyFiniteSignedRadonMeasure := Quotient (radonDifferenceSetoid E)

namespace LocallyFiniteSignedRadonMeasure

def ofDifference (p : RadonDifferencePair E) : LocallyFiniteSignedRadonMeasure E :=
  Quotient.mk (radonDifferenceSetoid E) p

def pairing (σ : LocallyFiniteSignedRadonMeasure E) (φ : C_c(E, ℝ)) : ℝ :=
  Quotient.lift (fun p => radonDifferencePairing E p φ)
    (fun p q h => by
      change ∀ ψ : C_c(E, ℝ), radonDifferencePairing E p ψ = radonDifferencePairing E q ψ at h
      exact h φ) σ

/-- The uniformity, and hence topology, is induced by all literal C_c pairings. -/
instance : UniformSpace (LocallyFiniteSignedRadonMeasure E) :=
  UniformSpace.comap
    (fun σ : LocallyFiniteSignedRadonMeasure E => fun φ : C_c(E, ℝ) => pairing E σ φ)
    inferInstance

/-- The topology used by the signed vague definitions is the compact-test
topology. This direct instance takes precedence over the general quotient
topology on representatives. -/
instance (priority := 1100) instVagueTopology : TopologicalSpace (LocallyFiniteSignedRadonMeasure E) :=
  (inferInstance : UniformSpace (LocallyFiniteSignedRadonMeasure E)).toTopologicalSpace

instance : MeasurableSpace (LocallyFiniteSignedRadonMeasure E) :=
  borel (LocallyFiniteSignedRadonMeasure E)
instance : BorelSpace (LocallyFiniteSignedRadonMeasure E) := ⟨rfl⟩

def VagueConverges {ι : Type*} (l : Filter ι)
    (σ : ι → LocallyFiniteSignedRadonMeasure E) (τ : LocallyFiniteSignedRadonMeasure E) : Prop :=
  Tendsto σ l (𝓝 τ)

def VagueAlmostSurely {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteSignedRadonMeasure E)
    (Z : Ω → LocallyFiniteSignedRadonMeasure E) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))

def VagueLawConverges {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → LocallyFiniteSignedRadonMeasure E)
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q] (Z : Ωlimit → LocallyFiniteSignedRadonMeasure E) : Prop :=
  LawConverges P X Q Z

/-- Exact uniform-space convergence in probability, without choosing a metric. -/
def VagueInProbabilityUniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteSignedRadonMeasure E)
    (Z : Ω → LocallyFiniteSignedRadonMeasure E) : Prop :=
  ∀ V ∈ 𝓤 (LocallyFiniteSignedRadonMeasure E),
    Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ V}) atTop (𝓝 0)

def VagueInProbabilityByTests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteSignedRadonMeasure E)
    (Z : Ω → LocallyFiniteSignedRadonMeasure E) : Prop :=
  ∀ φ : C_c(E, ℝ),
    TendstoInMeasure P (fun n ω => pairing E (X n ω) φ) atTop
      (fun ω => pairing E (Z ω) φ)

/-- A compatible metric is an explicit premise. Its existence on the whole
signed space is neither assumed by a definition nor asserted by this theorem. -/
def CompatibleVagueMetric (m : MetricSpace (LocallyFiniteSignedRadonMeasure E)) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    inferInstanceAs (TopologicalSpace (LocallyFiniteSignedRadonMeasure E))

variable [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Signed Radon differences agree precisely on relatively compact Borel sets.
Both positive cross-sums may have infinite total mass, so cancellation takes
place only on finite local values. -/
theorem pairing_eq_iff_relCompact_values (p q : RadonDifferencePair E) :
    (∀ φ : C_c(E, ℝ), radonDifferencePairing E p φ = radonDifferencePairing E q φ) ↔
      ∀ B : Set E, MeasurableSet B → IsCompact (closure B) →
        p.1.toMeasure.real B - p.2.toMeasure.real B =
          q.1.toMeasure.real B - q.2.toMeasure.real B := by
  let μ := p.1.toMeasure + q.2.toMeasure
  let ν := q.1.toMeasure + p.2.toMeasure
  have hAdd (r s : LocallyFiniteRadonMeasure E) :
      IsLocallyFiniteMeasure (r.toMeasure + s.toMeasure) := by
    constructor
    intro x
    obtain ⟨U,hUx,hU,hULt⟩ := r.toMeasure.exists_isOpen_measure_lt_top x
    obtain ⟨V,hVx,hV,hVLt⟩ := s.toMeasure.exists_isOpen_measure_lt_top x
    refine ⟨U ∩ V,(hU.inter hV).mem_nhds ⟨hUx,hVx⟩,?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_left).trans_lt hULt,
        (measure_mono inter_subset_right).trans_lt hVLt⟩
  let : IsLocallyFiniteMeasure μ := hAdd p.1 q.2
  let : IsLocallyFiniteMeasure ν := hAdd q.1 p.2
  have hTest :
      (∀ φ : C_c(E, ℝ), radonDifferencePairing E p φ = radonDifferencePairing E q φ) ↔ μ = ν := by
    constructor
    · intro h
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro φ
      have he := h φ
      unfold radonDifferencePairing at he
      rw [show μ = _ from rfl, show ν = _ from rfl, integral_add_measure φ.integrable φ.integrable,
        integral_add_measure φ.integrable φ.integrable]
      linarith only [he]
    · intro h φ
      have he := congrArg (fun m : Measure E => ∫ x, φ x ∂m) h
      rw [show μ = _ from rfl, show ν = _ from rfl, integral_add_measure φ.integrable φ.integrable,
        integral_add_measure φ.integrable φ.integrable] at he
      unfold radonDifferencePairing
      linarith only [he]
  rw [hTest]
  have hReal (r s : LocallyFiniteRadonMeasure E) (A : Set E) (hA : IsCompact (closure A)) :
      (r.toMeasure + s.toMeasure).real A = r.toMeasure.real A + s.toMeasure.real A := by
    have hr : r.toMeasure A ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt (hA.measure_lt_top (μ := r.toMeasure))).ne
    have hs : s.toMeasure A ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt (hA.measure_lt_top (μ := s.toMeasure))).ne
    simp only [measureReal_def, Measure.add_apply, ENNReal.toReal_add hr hs]
  constructor
  · intro h A _ hA
    have he := congrArg (fun m : Measure E => m.real A) h
    change (p.1.toMeasure + q.2.toMeasure).real A =
      (q.1.toMeasure + p.2.toMeasure).real A at he
    rw [hReal p.1 q.2 A hA, hReal q.1 p.2 A hA] at he
    linarith only [he]
  · intro h
    ext B hB
    let S (n : ℕ) := B ∩ compactCovering E n
    have hMono : Monotone S := fun _ _ hnm => inter_subset_inter_right B (compactCovering_subset E hnm)
    have hUnion : (⋃ n, S n) = B := by simp only [S, ← inter_iUnion, iUnion_compactCovering, inter_univ]
    have hLocal (n : ℕ) : μ (S n) = ν (S n) := by
      have hC := isCompact_compactCovering E n
      have hClosure : IsCompact (closure (S n)) :=
        hC.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right hC.isClosed)
      have he := h (S n) (hB.inter hC.isClosed.measurableSet) hClosure
      have hVal : μ.real (S n) = ν.real (S n) := by
        change (p.1.toMeasure + q.2.toMeasure).real (S n) =
          (q.1.toMeasure + p.2.toMeasure).real (S n)
        rw [hReal p.1 q.2 _ hClosure, hReal q.1 p.2 _ hClosure]
        linarith only [he]
      have hμ : μ (S n) ≠ ⊤ :=
        ((measure_mono subset_closure).trans_lt (hClosure.measure_lt_top (μ := μ))).ne
      have hν : ν (S n) ≠ ⊤ :=
        ((measure_mono subset_closure).trans_lt (hClosure.measure_lt_top (μ := ν))).ne
      simpa only [measureReal_def, ENNReal.ofReal_toReal hμ, ENNReal.ofReal_toReal hν] using
        congrArg ENNReal.ofReal hVal
    have hμ := tendsto_measure_iUnion_atTop (μ := μ) hMono
    have hν := tendsto_measure_iUnion_atTop (μ := ν) hMono
    rw [hUnion] at hμ hν
    exact tendsto_nhds_unique hμ (hν.congr fun n => (hLocal n).symm)

/-- The probability definition is the actual C_c-induced uniformity. -/
theorem vague_probability_uniform_iff_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteSignedRadonMeasure E)
    (Z : Ω → LocallyFiniteSignedRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    VagueInProbabilityUniform E P X Z ↔ VagueInProbabilityByTests E P X Z := by
  unfold VagueInProbabilityUniform VagueInProbabilityByTests
  rw [show (𝓤 (LocallyFiniteSignedRadonMeasure E)) =
    (UniformSpace.comap (pairing E) (inferInstance : UniformSpace (C_c(E, ℝ) → ℝ))).uniformity from rfl]
  simpa only [tendstoInMeasure_iff_dist] using
    (comap_uniform_probability_iff (pairing E) (fun _ => P) X (fun _ => Z))

private theorem signed_vague_separableSpace : SeparableSpace (LocallyFiniteSignedRadonMeasure E) := by
  let : SeparableSpace (LocallyFiniteRadonMeasure E) := LocallyFiniteRadonMeasure.vague_separableSpace E
  have hSurj : Function.Surjective (ofDifference E) := by
    intro σ
    induction σ using Quotient.inductionOn with
    | _ p => exact ⟨p,rfl⟩
  refine hSurj.denseRange.separableSpace ?_
  change @Continuous _ _ _ (TopologicalSpace.induced (pairing E) inferInstance) (ofDifference E)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro φ
  have hEval : Continuous (fun μ : LocallyFiniteRadonMeasure E => ∫ x, φ x ∂μ.toMeasure) :=
    (continuous_apply φ).comp (continuous_induced_dom : Continuous
      (fun μ : LocallyFiniteRadonMeasure E => fun ψ : C_c(E,ℝ) => ∫ x, ψ x ∂μ.toMeasure))
  exact (hEval.comp continuous_fst).sub (hEval.comp continuous_snd)

/-- Metric comparison is conditional and does not assert signed metrizability. -/
theorem vague_probability_tests_iff_metric {Ω : Type*} [MeasurableSpace Ω]
    (m : MetricSpace (LocallyFiniteSignedRadonMeasure E)) (hm : CompatibleVagueMetric E m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteSignedRadonMeasure E)
    (Z : Ω → LocallyFiniteSignedRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    VagueInProbabilityByTests E P X Z ↔
      (letI : MetricSpace (LocallyFiniteSignedRadonMeasure E) := m
       TendstoInMeasure P X atTop Z) := by
  let : SeparableSpace (LocallyFiniteSignedRadonMeasure E) := signed_vague_separableSpace E
  let zero : LocallyFiniteRadonMeasure E := ⟨0,inferInstance,inferInstance⟩
  let : Nonempty (LocallyFiniteSignedRadonMeasure E) := ⟨ofDifference E (zero,zero)⟩
  rw [← vague_probability_uniform_iff_tests E P X Z hX hZ]
  exact uniform_probability_iff_metric
    (inferInstance : UniformSpace (LocallyFiniteSignedRadonMeasure E)) rfl m hm P X Z hZ

end LocallyFiniteSignedRadonMeasure

namespace LocallyFiniteRadonMeasure

def CompatibleVagueMetric (m : MetricSpace (LocallyFiniteRadonMeasure E)) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    inferInstanceAs (TopologicalSpace (LocallyFiniteRadonMeasure E))

variable [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Nonnegative Radon convergence in probability in the actual induced uniformity. -/
theorem vague_probability_uniform_iff_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteRadonMeasure E) (Z : Ω → LocallyFiniteRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    VagueInProbabilityUniform E P X Z ↔ VagueInProbabilityByTests E P X Z := by
  simpa only [VagueInProbabilityUniform, VagueInProbabilityByTests, vagueUniformSpace,
    tendstoInMeasure_iff_dist] using
    (comap_uniform_probability_iff (fun μ : LocallyFiniteRadonMeasure E =>
      fun φ : C_c(E, ℝ) => ∫ x, φ x ∂μ.toMeasure) (fun _ => P) X (fun _ => Z))

theorem vague_probability_tests_iff_metric {Ω : Type*} [MeasurableSpace Ω]
    (m : MetricSpace (LocallyFiniteRadonMeasure E)) (hm : CompatibleVagueMetric E m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteRadonMeasure E) (Z : Ω → LocallyFiniteRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    VagueInProbabilityByTests E P X Z ↔
      (letI : MetricSpace (LocallyFiniteRadonMeasure E) := m
       TendstoInMeasure P X atTop Z) := by
  let : SeparableSpace (LocallyFiniteRadonMeasure E) := vague_separableSpace E
  let : Nonempty (LocallyFiniteRadonMeasure E) := ⟨⟨0,inferInstance,inferInstance⟩⟩
  rw [← vague_probability_uniform_iff_tests E P X Z hX hZ]
  exact uniform_probability_iff_metric (vagueUniformSpace E) (vagueUniformSpace_topology E) m hm P X Z hZ

theorem vague_probability_constant_uniform_iff_tests {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → LocallyFiniteRadonMeasure E) (ν : LocallyFiniteRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) (P n)) :
    VagueInProbabilityToConstantUniform E P X ν ↔
      VagueInProbabilityToConstantByTests E P X ν := by
  simpa only [VagueInProbabilityToConstantUniform, VagueInProbabilityToConstantByTests,
    vagueUniformSpace, Real.dist_eq] using
    (comap_uniform_probability_iff (fun μ : LocallyFiniteRadonMeasure E =>
      fun φ : C_c(E, ℝ) => ∫ x, φ x ∂μ.toMeasure) P X (fun _ _ => ν))

theorem vague_probability_constant_tests_iff_metric {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (m : MetricSpace (LocallyFiniteRadonMeasure E)) (hm : CompatibleVagueMetric E m)
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → LocallyFiniteRadonMeasure E) (ν : LocallyFiniteRadonMeasure E)
    (hX : ∀ n, AEMeasurable (X n) (P n)) :
    VagueInProbabilityToConstantByTests E P X ν ↔
      (letI : MetricSpace (LocallyFiniteRadonMeasure E) := m
       ∀ ε : ℝ, 0 < ε →
         Tendsto (fun n => P n {ω | ε ≤ dist (X n ω) ν}) atTop (𝓝 0)) := by
  rw [← vague_probability_constant_uniform_iff_tests E P X ν hX]
  unfold VagueInProbabilityToConstantUniform
  rw [uniform_constant_probability_iff]
  have hTop : (vagueUniformSpace E).toTopologicalSpace =
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    (vagueUniformSpace_topology E).trans hm.symm
  rw [hTop]
  let : MetricSpace (LocallyFiniteRadonMeasure E) := m
  constructor
  · intro h ε hε
    simpa only [Metric.mem_ball, not_lt] using h (Metric.ball ν ε) (Metric.ball_mem_nhds ν hε)
  · intro h V hV
    obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hω
    change ε ≤ dist (X n ω) ν
    exact not_lt.mp fun hdist => hω (hSub (Metric.mem_ball.mpr hdist))

end LocallyFiniteRadonMeasure

end WP.Probability
