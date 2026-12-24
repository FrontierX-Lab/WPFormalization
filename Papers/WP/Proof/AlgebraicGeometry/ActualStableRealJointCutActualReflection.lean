import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairZero
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutReflectedRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedMass

/-! The actual cusp representation and height have uniform perturbed mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Topology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
variable {g n : ℕ} (h : 2 < 2 * g + n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery

local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "νₙ" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)

def ActualReflection (J : Identification g (Cₙ)) : Prop :=
  ReflectsChart (Cₙ) (Surface.orbitIdentification h (Surface.uniformizes h)
    (Surface.algebraizes h) (Surface.Comparison.algebraic_maps h)) J

set_option maxHeartbeats 1700000 in
-- Keep the same actual uniformization and gauge for all measurable cutoff events.
theorem rechart_reflection (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      Recharts (hr := h) (Cₙ) J (N.metrics.curvature 0) ∧
      (∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (N.metrics.curvature 0 i x)) ∧
      ActualReflection h J ∧ PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m), ∃ H : Height h,
      (∀ i, Boundary.UniformPerturbations N H (A.normalized (comparisons h) i)) ∧
      ∀ (κ : Type) [Fintype κ] (μ : κ → BorderedWP.Moduli (Pₙ) 0 → ℝ) (δ : ℕ → κ → ℝ),
      (∀ i, Measurable (μ i)) → (∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ))) →
      ∀ a : κ → ℝ, Tendsto (fun j => ∑ i, ∫ z,
        mask a (δ j) μ (J.points h (sectionFN (Fₙ) hσ) O A i z) *
          weightedDensity h A (regular h 0 ((N.metrics.gauge 0 H).truncate j)) i z)
        atTop (𝓝 ((νₙ) (retained a μ)).toReal) := by
  let j : Fin (WP.dimension g n) := ⟨0, hd⟩
  obtain ⟨R, hp, hl⟩ := marked_cut (Dₙ) j (actualWPPeripheral_positive _ _ _)
  obtain ⟨μ, hm⟩ := thick_metric h
  obtain ⟨W, hW⟩ := Forget.Fibre.System.adapted_windows (frames h) h
  let N := markedScalar μ hW (flat_nodes h hm)
  have hn : ∀ i, ∀ x ∈ smoothOpen h i, Semipositive N i x :=
    fun _ _ hx => marked_positive μ hW hx (flat_nodes h hm)
  have hα : ∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (N.metrics.curvature 0 i x) :=
    fun i x hx => Surface.semipositive_liouville h N i hx (hn i x hx)
  let _ := actual_marking_countable h
  let U := Surface.uniformizes h
  let J := Surface.orbitIdentification h U (Surface.algebraizes h)
    (Surface.Comparison.algebraic_maps h)
  obtain ⟨J', σ, hσ, hJ, hB, hE, hR⟩ := reflected_pair_recharts (hr := h) (Fₙ) (Cₙ)
    (actualWPPeripheral_positive _ _ _) j R hp hl J (N.metrics.curvature 0) (by
      intro i x hx
      obtain ⟨f, hf, ht, hh⟩ := marked_read μ hW hm j R hp hl i x hx
      refine ⟨f, hf, ?_, hh⟩
      filter_upwards [ht] with z hz
      obtain ⟨hs, hu⟩ := hz
      exact ⟨hs, Surface.UniformizedBy.unique h _ (f z)
        (U ((domains h).curve i (complexify _ z))).choose_spec hu⟩)
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n h 0 (fun _ => le_rfl)
  let F := sectionFN (Fₙ) hσ
  let O' : OrbifoldMeasureCharts (Pₙ) F (Mₙ) (Cₙ) (νₙ) := O.retargetSamePhysicalCuffs
  have hπ := J'.point_measurable h F O' _ hJ
  have hreads : PairReads h J' := by
    intro Y hy
    exact ⟨(U Y).choose, (U Y).choose_spec, hR Y hy⟩
  refine ⟨σ, hσ, J', N, O', hJ, hB, hα, hE, hreads, hπ, fun m A => ?_⟩
  obtain ⟨H, hb, hH⟩ := Boundary.perturbed_area h A N hn (marked_bounded μ hW hd hm)
  exact ⟨H, hb, fun _ _ _ _ hμ hδ => J'.cut_area h F O' A N.metrics H
    (regular_packet (hr := h) _ _ _ _ hJ hα) (critical_free (hr := h) _ _ _ _ hJ hα)
    hπ hH hμ hδ⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
