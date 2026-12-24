import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutCharts

/-! The original ordered reference cover inherits a canonical orbifold WP
measure from the actual source charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.BoundaryRelabelProposal

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
    (b : Fin r → Deck S.reference.val)

local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup b
local notation "Q" => G.Moduli g n (fun _ => 0)
local notation "Z" => ReferenceOrderedCutCover S b
local notation "ρ" => markedToReferenceOrderedCutCover S b
local notation "p" => referenceOrderedCutToOriginal S b
local notation "ν" => G.wpMeasure g n (fun _ => 0)
local notation "μ" => markedFNMeasure S.fn

local instance referenceCoverAction : MulAction K M := S.markingAction.action

private def referenceSection : Q → M := S.exists_measurable_marked_section.choose

private theorem measurable_referenceSection : Measurable (referenceSection S) :=
  S.exists_measurable_marked_section.choose_spec.1

private theorem rightInverse_referenceSection : Function.RightInverse (referenceSection S) S.q :=
  S.exists_measurable_marked_section.choose_spec.2

local notation "σ" => referenceSection S

private def referenceCosetMeasure (q : Q) : Measure Z :=
  Measure.sum (fun c : K ⧸ J => Measure.dirac (ρ (c.out⁻¹ • σ q)))

private theorem referenceCosetMeasure_apply (E : Set Z) (hE : MeasurableSet E) (q : Q) :
    referenceCosetMeasure S b q E = coverOrbitSum J ρ (E.indicator 1) (σ q) := by
  simp only [referenceCosetMeasure, coverOrbitSum, Measure.sum_apply _ hE, Measure.dirac_apply' _ hE]

private theorem measurable_referenceCosetMeasure : Measurable (referenceCosetMeasure S b) := by
  let : Countable K := S.sourceMarkingGroup_countable
  let : Countable (K ⧸ J) := (QuotientGroup.mk_surjective (s := J)).countable
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp_rw [referenceCosetMeasure_apply S b E hE, coverOrbitSum]
  exact Measurable.tsum fun c => (measurable_const.indicator hE).comp
    ((measurable_markedToReferenceOrderedCutCover S b).comp
      ((S.charts.marked_invariant c.out⁻¹).measurable.comp (measurable_referenceSection S)))

private theorem actualSource_fibres (x y : M) : S.q x = S.q y ↔ ∃ k : K, k • x = y := by
  change S.moduli (forgetMarking S.referencePeripheral x) =
    S.moduli (forgetMarking S.referencePeripheral y) ↔ _
  rw [S.moduli.injective.eq_iff]
  exact S.markingAction.orbit_fibres x y

/-- The full orbifold WP measure of the actual ordered reference cover. -/
def referenceOrderedCutWP : Measure Z := (ν).bind (referenceCosetMeasure S b)

/-- On every genuine translated chart, the ordered-cover measure pulls back
to exactly the original marked FN measure divided by the definite chart's
subgroup stabilizer. -/
theorem referenceOrderedCutWP_chart (i : ℕ) (k : K) :
    (referenceOrderedCutWP S b).restrict (ρ '' referenceOrderedCutChart S i k) =
      ((Nat.card (referenceOrderedCutChartStabilizer S b i k) : ℝ≥0∞))⁻¹ •
        ((μ).restrict (referenceOrderedCutChart S i k)).map ρ := by
  let : Countable K := S.sourceMarkingGroup_countable
  let V := referenceOrderedCutChart S i k
  let U := S.charts.domain i
  have hV : MeasurableSet V := (referenceOrderedCutChart_open S i k).measurableSet
  have hVρ : MeasurableSet (ρ '' V) :=
    ((isOpenMap_markedToReferenceOrderedCutCover S b) V (referenceOrderedCutChart_open S i k)).measurableSet
  have hUπ : MeasurableSet (S.q '' U) := S.charts.image_measurable i
  let L := actualStabilizer S.referencePeripheral S.markingAction (S.charts.centre i)
  let T := referenceOrderedCutChartStabilizer S b i k
  let : Finite L := S.charts.stabilizer_finite i
  let : Finite T := referenceOrderedCutChartStabilizer_finite S b i k
  have hρ := measurable_markedToReferenceOrderedCutCover S b
  have hκ := measurable_referenceCosetMeasure S b
  ext C hC
  let E := C ∩ ρ '' V
  have hE : MeasurableSet E := hC.inter hVρ
  have hEV : E ⊆ ρ '' V := inter_subset_right
  have hEU : p '' E ⊆ S.q '' U := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := hw
    obtain ⟨x, hx, rfl⟩ := hEV hw'
    rw [referenceOrderedCutToOriginal_marked, ← referenceOrderedCutChart_parent_image S i k]
    exact ⟨x, hx, rfl⟩
  have hSupp (q : Q) (hq : q ∉ S.q '' U) : referenceCosetMeasure S b q E = 0 := by
    rw [referenceCosetMeasure_apply S b _ hE, coverOrbitSum]
    calc
      _ = ∑' _ : K ⧸ J, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro c
        apply indicator_of_notMem
        intro h
        have hq' : S.q (c.out⁻¹ • σ q) = q := by
          exact (((actualSource_fibres S (σ q) (c.out⁻¹ • σ q)).mpr ⟨c.out⁻¹, rfl⟩).symm).trans
            (rightInverse_referenceSection S q)
        exact hq (hq' ▸ (hEU ⟨_, h, referenceOrderedCutToOriginal_marked S b _⟩))
      _ = 0 := tsum_zero
  have hPull (x : M) : referenceCosetMeasure S b (S.q x) E = coverOrbitSum J ρ (E.indicator 1) x := by
    rw [referenceCosetMeasure_apply S b _ hE]
    obtain ⟨a, ha⟩ := (actualSource_fibres S x (σ (S.q x))).mp (rightInverse_referenceSection S (S.q x)).symm
    rw [← ha, coverOrbitSum_invariant J ρ (markedToReferenceOrderedCutCover_fibres S b)]
  have hInd : (S.q '' U).indicator (fun q => referenceCosetMeasure S b q E) =
      fun q => referenceCosetMeasure S b q E := by
    funext q
    by_cases hq : q ∈ S.q '' U
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq, hSupp q hq]
  have hL : referenceOrderedCutWP S b E = ((Nat.card L : ℝ≥0∞))⁻¹ *
      (∫⁻ x in U, coverOrbitSum J ρ (E.indicator 1) x ∂μ) := by
    have hκE : Measurable (fun q => referenceCosetMeasure S b q E) := (Measure.measurable_coe hE).comp hκ
    have hMeasure : (ν).restrict (S.q '' U) = ((Nat.card L : ℝ≥0∞))⁻¹ •
        ((μ).restrict U).map S.q := S.charts.measure_eq i
    rw [referenceOrderedCutWP, Measure.bind_apply hE hκ.aemeasurable, ← hInd,
      lintegral_indicator hUπ, hMeasure,
      lintegral_smul_measure, lintegral_map hκE S.q_measurable]
    simp_rw [hPull]
    rfl
  have hMass := orbitChart_coset_indicator_unfold (μ) J S.q ρ p
    (fun x => (referenceOrderedCutToOriginal_marked S b x).symm) (actualSource_fibres S)
    (markedToReferenceOrderedCutCover_fibres S b) hρ S.charts.marked_invariant U V
    ((S.charts.domain_open i).measurableSet) hV L T (S.charts.invariant i) (S.charts.separated i)
    (referenceOrderedCutChart_invariant S b i k) (referenceOrderedCutChart_separated S b i k)
    E hE hEV hEU
  rw [Measure.restrict_apply hC, Measure.smul_apply, Measure.map_apply hρ hC, Measure.restrict_apply (hC.preimage hρ)]
  change referenceOrderedCutWP S b E = ((Nat.card T : ℝ≥0∞))⁻¹ * μ (ρ ⁻¹' C ∩ V)
  rw [hL]
  change ((Nat.card L : ℝ≥0∞))⁻¹ *
      (∫⁻ x in U, ∑' c : K ⧸ J, E.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x)) ∂μ) = _
  rw [hMass]
  congr 2
  ext x
  change (x ∈ V ∧ ρ x ∈ C ∧ ρ x ∈ ρ '' V) ↔ ρ x ∈ C ∧ x ∈ V
  constructor
  · exact fun ⟨hx, hC, _⟩ => ⟨hC, hx⟩
  · exact fun ⟨hC, hx⟩ => ⟨hx, hC, x, hx, rfl⟩

/-- Full actual countable marked WP charts for the ordered cover. -/
def referenceOrderedCutWP_charts : MeasuredOrbitCharts J (μ) ρ (referenceOrderedCutWP S b) := by
  let : Countable K := S.sourceMarkingGroup_countable
  let e := (exists_surjective_nat (ℕ × K)).choose
  have he : Function.Surjective e := (exists_surjective_nat (ℕ × K)).choose_spec
  exact {
    domain := fun i => referenceOrderedCutChart S (e i).1 (e i).2
    stabilizer := fun i => referenceOrderedCutChartStabilizer S b (e i).1 (e i).2
    finite := fun i => referenceOrderedCutChartStabilizer_finite S b (e i).1 (e i).2
    measurable_domain := fun i => (referenceOrderedCutChart_open S (e i).1 (e i).2).measurableSet
    measurable_image := fun i => ((isOpenMap_markedToReferenceOrderedCutCover S b) _
      (referenceOrderedCutChart_open S (e i).1 (e i).2)).measurableSet
    invariant := fun i => referenceOrderedCutChart_invariant S b (e i).1 (e i).2
    separated := fun i => referenceOrderedCutChart_separated S b (e i).1 (e i).2
    cover := by
      apply eq_univ_iff_forall.mpr
      intro z
      obtain ⟨j, hj⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp (referenceOrderedCutChart_cover S b) z)
      obtain ⟨i, rfl⟩ := he j
      exact mem_iUnion.mpr ⟨i, hj⟩
    measure_eq := fun i => referenceOrderedCutWP_chart S b (e i).1 (e i).2 }

/-- The canonical ordered-cover WP measure has the same unconditional
unfolding formula for every Borel test on the physical reference cover. -/
theorem referenceOrderedCutWP_lintegral :
    ∃ τ : Q → M, Measurable τ ∧ Function.RightInverse τ S.q ∧
      ∀ (f : Z → ℝ≥0∞), Measurable f →
        Measurable (fun q => ∑' c : K ⧸ J, f (ρ (c.out⁻¹ • τ q))) ∧
        (∫⁻ q, ∑' c : K ⧸ J, f (ρ (c.out⁻¹ • τ q)) ∂ν) = ∫⁻ z, f z ∂referenceOrderedCutWP S b :=
  referenceOrderedCutCover_lintegral S b (referenceOrderedCutWP S b) (referenceOrderedCutWP_charts S b)

/-- Any actual finite-isotropy atlas on the same ordered cover with the same
marked FN measure identifies its full measure with the canonical one. -/
theorem referenceOrderedCutWP_unique (η : Measure Z) (F : MeasuredOrbitCharts J (μ) ρ η) :
    referenceOrderedCutWP S b = η := by
  let : Countable K := S.sourceMarkingGroup_countable
  let C := referenceOrderedCutWP_charts S b
  exact orbitAtlas_measure_unique (μ) ρ (measurable_markedToReferenceOrderedCutCover S b)
    (markedToReferenceOrderedCutCover_fibres S b) (fun a : J => S.charts.marked_invariant a.val)
    (referenceOrderedCutWP S b) η C.domain F.domain C.stabilizer F.stabilizer
    C.finite F.finite C.measurable_domain F.measurable_domain C.measurable_image F.measurable_image
    C.invariant C.separated F.invariant F.separated C.cover F.cover C.measure_eq F.measure_eq

end WP.V5.GenuineChildCut
