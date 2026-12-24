import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActualReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracksIntegrable

/-! Retain the local domination witness together with the threshold comparison. -/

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

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀

open Boundary

def GoodPotential (N : Scalar h 0) : Prop :=
  (∀ i, ∀ x ∈ smoothOpen h i, Semipositive N i x) ∧
    ∀ i, ∀ p ∈ (charts h).C.chart i,
      ∃ D : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖N.value i x‖ ≤ D

set_option maxHeartbeats 2700000 in
-- The two mass formulas share a dependent chart family and a regularization.
theorem energy_tracks (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      Recharts (hr := h) (Cₙ) J (N.metrics.curvature 0) ∧
      GoodPotential h N ∧ ActualReflection h J ∧ PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m),
      (∃ H : Height h, ∀ b, UniformPerturbations N H (A.normalized (comparisons h) b)) ∧
      (∀ (μ : BorderedWP.Moduli (Pₙ) 0 → ℝ), Measurable μ → ∀ a : ℝ, 0 < a →
      ∀ (θ : Index (families h) → V → Alt d₀ 1) (T : Index (families h) → V → Alt d₀ 2),
      (∀ b, ∀ x ∈ smoothPart h (A.piece b),
        BandActive a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
          (θ (A.piece b).target) (T (A.piece b).target) x) →
      (∀ b, ∀ x ∈ smoothOpen h (A.piece b).target, liouville
        (N.metrics.curvature 0 (A.piece b).target x) ≠ 0 →
        Turns a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
          (θ (A.piece b).target) (T (A.piece b).target)
          (N.metrics.curvature 0 (A.piece b).target x) x) →
      ∃ δ, Shrinks (hr := h) a δ ∧
      (∀ j b, Integrable (fun x => (A.normalized (comparisons h) b).realWeight x *
        liouville (N.metrics.curvature 0 (A.piece b).target x +
          turn a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
            (δ (A.piece b).target j) (θ (A.piece b).target) (T (A.piece b).target) x))) ∧
      Tendsto (fun j => ∑ b, ∫ x, (A.normalized (comparisons h) b).realWeight x *
        liouville (N.metrics.curvature 0 (A.piece b).target x +
          turn a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
            (δ (A.piece b).target j) (θ (A.piece b).target) (T (A.piece b).target) x))
        atTop (𝓝 ((νₙ) {x | a ≤ μ x}).toReal)) := by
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
  refine ⟨σ, hσ, J', N, O', hJ, hB, ⟨hn,marked_bounded_near μ hW hd hm⟩,
    hE, hreads, hπ, fun m A => ?_⟩
  obtain ⟨H, he, hH⟩ := Boundary.perturbed_area h A N hn (marked_bounded μ hW hd hm)
  have he : ∀ i, UniformPerturbations N H (A.normalized (comparisons h) i) := he
  refine ⟨⟨H, he⟩,fun μ hμ a ha θ T ht hv => ?_⟩
  let f := fun b => μ ∘ J'.points h F O' A b
  have hf (b) : Measurable (f b) := hμ.comp (hπ _)
  let r : Unit → ℝ := fun _ => a
  have hr : ∀ k, 0 < r k := fun _ => ha
  have hl := tendsto_finsetSum Finset.univ fun b _ =>
    regularized_mass N H _ (he b) r hr (fun _ => f b) (fun _ => hf b)
  have hu := J'.cut_area h F O' A N.metrics H
    (regular_packet (hr := h) _ _ _ _ hJ hα) (critical_free (hr := h) _ _ _ _ hJ hα)
    hπ hH (μ := fun _ : Unit => μ) (δ := Boundary.scale r) (fun _ => hμ) (scale_tendsto hr) r
  simp_rw [piece_density h] at hu
  simp only [retained, forall_const, r] at hl hu
  rw [← tendsto_nhds_unique hl hu]
  refine tracks_sum_integrable N H A he ha f θ T ht ?_
  intro b x hx
  exact ((frequent_regular _ _ _ _ hJ hα _ x hx.2).and_eventually
    ((smooth_open h _).eventually_mem hx.2)).mono fun y hy => hv b y hy.2 hy.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
