import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

/-! Actual based geodesic lassos, their closed/countable geometric screens,
and the explicit finite FULL window containing every possible deck collision. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.Compact
open WP.Geometry.HyperbolicDirichlet

/-- The original hyperbolic geodesic chord, in its existing Klein parameter.
It is not asserted to have unit speed. -/
def segment (a : PSL2) (t : unitInterval) : ℍ :=
  kleinSegment UpperHalfPlane.I (a • UpperHalfPlane.I) t

@[fun_prop] theorem continuous_segment :
    Continuous (fun p : PSL2 × unitInterval => segment p.1 p.2) := by
  have hc : Continuous (fun p : PSL2 × unitInterval => p.1 • UpperHalfPlane.I) := by fun_prop
  exact (continuous_kleinSegment UpperHalfPlane.I).comp (hc.prodMk continuous_snd)

theorem segment_zero (a : PSL2) : segment a 0 = UpperHalfPlane.I :=
  kleinSegment_zero _ _

theorem segment_one (a : PSL2) : segment a 1 = a • UpperHalfPlane.I :=
  kleinSegment_one _ _

/-- A genuine isometric hyperbolic line contains the entire chosen path. -/
theorem segment_isometric_line (a : PSL2) :
    ∃ gamma : ℝ → ℍ, Isometry gamma ∧ UpperHalfPlane.I ∈ range gamma ∧
      a • UpperHalfPlane.I ∈ range gamma ∧ ∀ t, segment a t ∈ range gamma :=
  kleinSegment_isometric_line _ _

def projectedSegment (Gamma : SurfaceGroup) (a : PSL2) (t : unitInterval) : OrbitSurface Gamma :=
  projection Gamma (segment a t)

theorem continuous_projectedSegment (Gamma : SurfaceGroup) (a : PSL2) :
    Continuous (projectedSegment Gamma a) :=
  (continuous_projection Gamma).comp
    (continuous_segment.comp (continuous_const.prodMk continuous_id))

theorem projectedSegment_endpoints (Gamma : SurfaceGroup) {a : PSL2}
    (ha : a ∈ Gamma.val.group) : projectedSegment Gamma a 0 = projectedSegment Gamma a 1 := by
  simp only [projectedSegment, segment_zero, segment_one]
  exact (projection_smul Gamma ⟨a, ha⟩ UpperHalfPlane.I).symm

/-- The entire actual lifted path stays in this closed root ball. -/
def rootScreen (n : ℕ) (a : PSL2) : Prop :=
  ∀ t : unitInterval, dist (segment a t) UpperHalfPlane.I ≤ (n : ℝ)

theorem isClosed_rootScreen (n : ℕ) : IsClosed {a : PSL2 | rootScreen n a} := by
  simp only [rootScreen, Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le
    ((continuous_segment.comp (continuous_id.prodMk continuous_const)).dist continuous_const)
    continuous_const

theorem exists_rootScreen (a : PSL2) : ∃ n : ℕ, rootScreen n a := by
  have hc : IsCompact (range (segment a)) :=
    isCompact_range (continuous_segment.comp (continuous_const.prodMk continuous_id))
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, fun t => (hr (mem_range_self t)).trans hn.le⟩

theorem mem_window_of_rootScreen (Gamma : SurfaceGroup) {a : PSL2} (n : ℕ)
    (ha : a ∈ Gamma.val.group) (hs : rootScreen n a) :
    a ∈ (actualFullWindow Gamma n).atoms := by
  apply (mem_actualFullWindow Gamma n a).mpr
  refine ⟨ha, ?_⟩
  simpa only [segment_one, displacement, smul_eq_act, dist_comm] using hs 1

/-- All self/cross path identifications in the original quotient are
recognized in the SAME explicit finite FULL window. -/
theorem collision_mem_window (Gamma : SurfaceGroup) {a b g : PSL2} (n : ℕ)
    (ha : rootScreen n a) (hb : rootScreen n b) (hg : g ∈ Gamma.val.group)
    (s t : unitInterval) (he : g • segment a s = segment b t) :
    g ∈ (actualFullWindow Gamma (2 * n)).atoms := by
  let K := range (segment a) ∪ range (segment b)
  have hK : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ) := by
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ha u
    · exact hb u
  exact mem_full_window_of_collides Gamma n hK hg
    ⟨segment a s, Or.inl (mem_range_self s), he.symm ▸ Or.inr (mem_range_self t)⟩

end WP.V5.Local.ConformalWitness.BasedLoops
