import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeterminantAnalytic
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap

/-! Nullity for the original moduli quotient can be proved before choosing a Borel representative
of the geometric predicate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Topology
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  {g n : ℕ} {hs : WP.Stable g n}

set_option maxHeartbeats 2300000 in
-- Saturation uses the exact countable marking action and its original measure-preserving charts.
/-- A marked FN null set has null image in the original WP quotient, including for arbitrary
subsets represented by their measurable null hulls. -/
theorem actual_wp_quotient_image_of_marked_fn_null (S : ClassicalWPTypeSource B g n hs)
    (E : Set (MarkedClass S.referencePeripheral))
    (hE : markedFNMeasure S.fn E = 0) : G.wpMeasure g n (fun _ => 0) (S.q '' E) = 0 := by
  let P := S.referencePeripheral
  let C := S.markingAction
  let K := MappingClass P S.markingGroup
  let ν := markedFNMeasure S.fn
  let _ : MulAction K (MarkedClass P) := C.action
  let _ : SecondCountableTopology (MarkedClass P) := S.fn.chart.isEmbedding.secondCountableTopology
  let H₀ := actualStabilizer P C (S.charts.centre 0)
  let _ : Finite H₀ := S.charts.stabilizer_finite 0
  let _ : Countable K := orbitChart_group_countable C.continuous (S.charts.domain 0)
    (S.charts.domain_open 0) ⟨S.charts.centre 0,S.charts.centre_mem 0⟩ H₀
    (S.charts.invariant 0) (S.charts.separated 0)
  obtain ⟨U,hEU,hU,hU₀⟩ := exists_measurable_superset_of_null hE
  obtain ⟨σ,hσ,hSec⟩ := exists_measurable_marked_section_of_charts P C S.fn S.moduli S.charts
  let τ := σ ∘ S.moduli.symm
  have hτ : Measurable τ := hσ.comp S.moduli.symm.measurable
  have hτq (x : G.Moduli g n (fun _ => 0)) : S.q (τ x) = x := by
    change S.moduli (forgetMarking P (σ (S.moduli.symm x))) = x
    rw [hSec,S.moduli.apply_symm_apply]
  have hOrbit (x y : MarkedClass P) : S.q x = S.q y ↔ ∃ a : K, move P C a x = y :=
    (S.moduli.injective.eq_iff).trans (C.orbit_fibres x y)
  have hImage : S.q '' U = ⋃ a : K, (move P C a ∘ τ) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha⟩ := (hOrbit (τ (S.q y)) y).mp (hτq (S.q y))
      exact mem_iUnion.mpr ⟨a,by change move P C a (τ (S.q y)) ∈ U; rwa [ha]⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      change move P C a (τ x) ∈ U at ha
      exact ⟨move P C a (τ x),ha,((hOrbit _ _).mpr ⟨a,rfl⟩).symm.trans (hτq x)⟩
  have hPre : S.q ⁻¹' (S.q '' U) = ⋃ a : K, move P C a ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨a,ha⟩ := (hOrbit x y).mp he.symm
      exact mem_iUnion.mpr ⟨a,by change move P C a x ∈ U; rwa [ha]⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact ⟨move P C a x,ha,((hOrbit _ _).mpr ⟨a,rfl⟩).symm⟩
  have hMeas : MeasurableSet (S.q '' U) := by
    rw [hImage]
    exact MeasurableSet.iUnion fun a => ((C.continuous a).measurable.comp hτ) hU
  have hNull (a : K) : ν (move P C a ⁻¹' U) = 0 := by
    have he := congrArg (fun μ => μ U) (S.charts.marked_invariant a).map_eq
    change (ν.map (move P C a)) U = ν U at he
    have hm : Measurable (move P C a) := (C.continuous a).measurable
    rw [Measure.map_apply hm hU] at he
    exact he.trans hU₀
  apply measure_mono_null (image_mono hEU)
  apply actual_wp_absolutelyContinuous_marked_fn_quotient S
  rw [Measure.map_apply S.q_measurable hMeas,hPre]
  exact measure_iUnion_null hNull

/-- Marked almost-everywhere compatibility of an arbitrary geometric quotient predicate
implies WP almost-everywhere compatibility on the actual full original moduli quotient. -/
theorem actual_wp_ae_of_marked_fn_quotient_ae (S : ClassicalWPTypeSource B g n hs)
    (p : G.Moduli g n (fun _ => 0) → Prop)
    (hp : ∀ᵐ x ∂markedFNMeasure S.fn, p (S.q x)) :
    ∀ᵐ y ∂G.wpMeasure g n (fun _ => 0), p y := by
  obtain ⟨σ,_,hSec⟩ := exists_measurable_marked_section_of_charts S.referencePeripheral
    S.markingAction S.fn S.moduli S.charts
  let E := {x | ¬p (S.q x)}
  have hE : markedFNMeasure S.fn E = 0 := ae_iff.mp hp
  rw [ae_iff]
  apply measure_mono_null _ (actual_wp_quotient_image_of_marked_fn_null S E hE)
  intro y hy
  refine ⟨σ (S.moduli.symm y),?_,?_⟩
  · change ¬p (S.q (σ (S.moduli.symm y)))
    change ¬p (S.moduli (forgetMarking S.referencePeripheral (σ (S.moduli.symm y))))
    rwa [hSec,S.moduli.apply_symm_apply]
  · change S.moduli (forgetMarking S.referencePeripheral (σ (S.moduli.symm y))) = y
    rw [hSec,S.moduli.apply_symm_apply]

/-- Countably many actual contact determinants with analytic marked row readouts and nonzero
witnesses can be removed in the original quotient even for a geometric predicate not known Borel. -/
theorem actual_wp_ae_of_nonzero_analytic_four_contact_families
    (S : ClassicalWPTypeSource B g n hs) {I : Type*} [Countable I]
    (M : I → FNCoordinateSpace g n → Fin 4 → SL(2, ℝ))
    (hRows : ∀ k (i : Fin 4) (j : Fin 2),
      AnalyticOnNhd ℝ (fun x => (M k x i) 1 j) (fnPositiveCone g n))
    (hWitness : ∀ k, ∃ x ∈ fnPositiveCone g n, actualOriginFourContactDefect (M k x) ≠ 0)
    (p : G.Moduli g n (fun _ => 0) → Prop)
    (hOriginal : ∀ x : PositiveFNDomain g n,
      (∀ k, actualOriginFourContactDefect (M k x.val) ≠ 0) → p (S.q (S.fn.chart.symm x))) :
    ∀ᵐ y ∂G.wpMeasure g n (fun _ => 0), p y := by
  apply actual_wp_ae_of_marked_fn_quotient_ae S p
  let e := S.fn.chart.symm.toMeasurableEquiv
  change ∀ᵐ x ∂(positiveCoordinateMeasure g n).map e, p (S.q x)
  apply e.measurableEmbedding.ae_map_iff.mpr
  apply Eventually.mono _ hOriginal
  apply ae_all_iff.mpr
  intro k
  exact actual_origin_four_contact_defect_fn_ae_ne_zero g n (M k) (hRows k) (hWitness k)

end WP.V5.Brownian.BC
