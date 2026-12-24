import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldCoveringIntegral
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection

/-! Unfolding over the original complete source measure and its literal
inverse-precomposition action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.WPSource.ClassicalWPTypeSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.BoundaryRelabelProposal

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)

local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup

local instance sourceMarkingAction : MulAction K M := S.markingAction.action

/-- The actual source charts in the subgroup-cover measure format. -/
def measuredOrbitCharts :
    MeasuredOrbitCharts K (markedFNMeasure S.fn) S.q (G.wpMeasure g n (fun _ => 0)) where
  domain := S.charts.domain
  stabilizer i := actualStabilizer S.referencePeripheral S.markingAction (S.charts.centre i)
  finite := S.charts.stabilizer_finite
  measurable_domain i := (S.charts.domain_open i).measurableSet
  measurable_image := S.charts.image_measurable
  invariant := S.charts.invariant
  separated := S.charts.separated
  cover := S.charts.cover
  measure_eq := S.charts.measure_eq

/-- The actual geometric marking group is countable by translates of one
open finite-isotropy chart in the actual positive FN domain. -/
theorem sourceMarkingGroup_countable : Countable K := by
  let : SecondCountableTopology M := S.fn.chart.isEmbedding.secondCountableTopology
  let J := (S.measuredOrbitCharts).stabilizer 0
  let : Finite J := (S.measuredOrbitCharts).finite 0
  exact orbitChart_group_countable S.markingAction.continuous (S.charts.domain 0)
    (S.charts.domain_open 0) ⟨S.charts.centre 0, S.charts.centre_mem 0⟩ J
    ((S.measuredOrbitCharts).invariant 0) ((S.measuredOrbitCharts).separated 0)

/-- The original unmarked WP measure unfolds to any subgroup quotient of its
actual marked action with the indicated marked FN measure identification. -/
theorem actualSource_orbifoldCover_lintegral {Z : Type z} [MeasurableSpace Z]
    (J : Subgroup K) (ρ : M → Z) (p : Z → G.Moduli g n (fun _ => 0))
    (hρM : Measurable ρ) (hpM : Measurable p) (hComm : ∀ x, S.q x = p (ρ x))
    (hρ : ∀ x y, ρ x = ρ y ↔ ∃ j : J, j • x = y)
    (η : Measure Z) (D : MeasuredOrbitCharts J (markedFNMeasure S.fn) ρ η) :
    ∃ σ : G.Moduli g n (fun _ => 0) → M, Measurable σ ∧ Function.RightInverse σ S.q ∧
      ∀ (f : Z → ℝ≥0∞), Measurable f →
        Measurable (fun q => ∑' c : K ⧸ J, f (ρ (c.out⁻¹ • σ q))) ∧
          (∫⁻ q, ∑' c : K ⧸ J, f (ρ (c.out⁻¹ • σ q)) ∂G.wpMeasure g n (fun _ => 0)) =
            ∫⁻ x, f x ∂η := by
  let : Countable K := S.sourceMarkingGroup_countable
  have hπ (x y : M) : S.q x = S.q y ↔ ∃ k : K, k • x = y := by
    change S.moduli (forgetMarking S.referencePeripheral x) =
      S.moduli (forgetMarking S.referencePeripheral y) ↔ _
    rw [S.moduli.injective.eq_iff]
    exact S.markingAction.orbit_fibres x y
  obtain ⟨σ, hσM, hσ⟩ := S.exists_measurable_marked_section
  refine ⟨σ, hσM, hσ, fun f hf => ?_⟩
  exact orbifoldCover_lintegral (markedFNMeasure S.fn) (G.wpMeasure g n (fun _ => 0)) η
    J S.q ρ p σ S.q_measurable hρM hpM hσM hσ hComm hπ hρ S.charts.marked_invariant
    S.measuredOrbitCharts D f hf

end WP.V5.Local.WPSource.ClassicalWPTypeSource
