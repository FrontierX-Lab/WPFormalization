import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLengthRecursion
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMeasuredCutSubgroupUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildMarkedChartSection
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistOrbitFubini
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredChildOrbitProduct

/-! Actual marking quotients at fixed nonnegative labelled boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal

structure Fixed where
  g : ℕ
  n : ℕ
  hs : WP.Stable g n
  L : Fin n → ℝ
  hp : ∀ i, 0 ≤ L i

namespace Fixed

variable (S : Fixed)

abbrev P := actualWPPeripheral S.g S.n S.hs
abbrev M := actualGeometricMarkingGroup S.P
abbrev G := MappingClass S.P S.M
abbrev X := BorderedWP.MarkedClass S.P S.L
abbrev Q := BorderedWP.Moduli S.P S.L
abbrev F := actualWPStableFN S.g S.n S.hs S.L S.hp
abbrev μ := BorderedWP.markedFNMeasure S.F
abbrev ν := actualWPStableMeasure S.g S.n S.hs S.L S.hp
abbrev proj : S.X → S.Q := BorderedWP.forgetMarking S.P S.L
abbrev act := BorderedWP.actualBorderedInversePrecompositionAction S.P S.L S.M

instance : MulAction S.G S.X := S.act.action

def atlas : BorderedWP.OrbifoldMeasureCharts S.P S.F S.M S.act S.ν :=
  (actualWPStableMeasure_orbifold S.g S.n S.hs S.L S.hp).some

instance : Countable S.G := by
  let : SecondCountableTopology S.X := S.F.chart.isEmbedding.secondCountableTopology
  let H := BorderedWP.actualStabilizer S.P S.L S.act (S.atlas.centre 0)
  let : Finite H := S.atlas.stabilizer_finite 0
  exact orbitChart_group_countable S.act.continuous (S.atlas.domain 0)
    (S.atlas.domain_open 0) ⟨_, S.atlas.centre_mem 0⟩ H
    (S.atlas.invariant 0) (S.atlas.separated 0)

instance : SigmaFinite S.μ := by
  let : SigmaFinite (positiveCoordinateMeasure S.g S.n) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  exact S.F.chart.symm.toMeasurableEquiv.measurableEmbedding.sigmaFinite_map

theorem measure_volume : S.ν Set.univ =
    actualWPModuliMeasure S.g S.n S.L Set.univ := by
  rw [ν, ← map_actualWPStableModuliEquiv, Measure.map_apply
    (actualWPStableModuliEquiv _ _ _ _ _).measurable MeasurableSet.univ, Set.preimage_univ]

instance : IsFiniteMeasure S.ν :=
  ⟨by rw [S.measure_volume]; exact (actualWPModuliMeasure_finite _ _ _ S.hs S.hp).lt_top⟩

def measured : MeasuredOrbitCharts S.G S.μ S.proj S.ν where
  domain := S.atlas.domain
  stabilizer i := BorderedWP.actualStabilizer S.P S.L S.act (S.atlas.centre i)
  finite := S.atlas.stabilizer_finite
  measurable_domain i := (S.atlas.domain_open i).measurableSet
  measurable_image := S.atlas.image_measurable
  invariant := S.atlas.invariant
  separated := S.atlas.separated
  cover := S.atlas.cover
  measure_eq := S.atlas.measure_eq

theorem measurable_proj : Measurable S.proj := BorderedWP.measurable_forgetMarking _ _

theorem section_exists : ∃ σ : S.Q → S.X, Measurable σ ∧ Function.RightInverse σ S.proj :=
  BorderedWP.exists_measurable_mixed_marked_section_of_charts S.P S.L S.act S.F S.atlas

theorem orbit (x y : S.X) : S.proj x = S.proj y ↔ ∃ a : S.G, a • x = y := S.act.orbit_fibres x y

theorem preserving (a : S.G) :
    MeasurePreserving (fun x : S.X => a • x) S.μ S.μ := S.atlas.marked_invariant a

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
