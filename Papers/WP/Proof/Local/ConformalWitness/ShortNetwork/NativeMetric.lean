import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The already defined actual effective-PSL orbit distance is a native metric.
Its topology is exactly the original quotient topology; no area is replaced. -/

noncomputable section

open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ShortNetwork

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CompactTopology

theorem deck_isometry (Gamma : SurfaceGroup) (g : Deck Gamma) :
    Isometry (fun z : ℍ => g • z) := by
  change Isometry (fun z : ℍ => (g : PSL2) • z)
  exact isometry_smul ℍ (g : PSL2)

theorem orbit_le_translate (Gamma : SurfaceGroup) (z w : ℍ) (g : Deck Gamma) :
    orbitDistance Gamma z w ≤ dist z (g • w) :=
  Metric.infDist_le_dist_of_mem (MulAction.mem_orbit _ _)

theorem orbit_le_dist (Gamma : SurfaceGroup) (z w : ℍ) :
    orbitDistance Gamma z w ≤ dist z w := by
  simpa only [one_smul] using orbit_le_translate Gamma z w 1

theorem orbit_le_swap (Gamma : SurfaceGroup) (z w : ℍ) :
    orbitDistance Gamma z w ≤ orbitDistance Gamma w z := by
  apply (Metric.le_infDist ⟨z, MulAction.mem_orbit_self z⟩).mpr
  rintro _ ⟨g, rfl⟩
  calc
    orbitDistance Gamma z w ≤ dist z (g⁻¹ • w) := orbit_le_translate Gamma _ _ _
    _ = dist (g • z) w := by
      simpa only [smul_inv_smul] using
        ((deck_isometry Gamma g).dist_eq z (g⁻¹ • w)).symm
    _ = dist w (g • z) := dist_comm _ _

theorem orbit_comm (Gamma : SurfaceGroup) (z w : ℍ) :
    orbitDistance Gamma z w = orbitDistance Gamma w z :=
  le_antisymm (orbit_le_swap Gamma z w) (orbit_le_swap Gamma w z)

theorem isClosed_actual_orbit (Gamma : SurfaceGroup) (w : ℍ) :
    IsClosed (MulAction.orbit (Deck Gamma) w) := by
  let : T2Space (OrbitSurface Gamma) := native_t2Space Gamma
  have he : MulAction.orbit (Deck Gamma) w = projection Gamma ⁻¹' {projection Gamma w} := by
    ext z
    change z ∈ MulAction.orbit (Deck Gamma) w ↔
      Quotient.mk (MulAction.orbitRel (Deck Gamma) ℍ) z = Quotient.mk _ w
    rw [Quotient.eq, MulAction.orbitRel_apply]
  rw [he]
  exact isClosed_singleton.preimage (continuous_projection Gamma)

theorem orbit_minimum (Gamma : SurfaceGroup) (z w : ℍ) :
    ∃ g : Deck Gamma, orbitDistance Gamma z w = dist z (g • w) := by
  obtain ⟨v, hv, hd⟩ := (isClosed_actual_orbit Gamma w).exists_infDist_eq_dist
    ⟨w, MulAction.mem_orbit_self w⟩ z
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hv
  exact ⟨g, hd⟩

theorem orbit_triangle (Gamma : SurfaceGroup) (x y z : ℍ) :
    orbitDistance Gamma x z ≤ orbitDistance Gamma x y + orbitDistance Gamma y z := by
  obtain ⟨g, hg⟩ := orbit_minimum Gamma x y
  obtain ⟨d, hd⟩ := orbit_minimum Gamma y z
  calc
    orbitDistance Gamma x z ≤ dist x ((g * d) • z) := orbit_le_translate Gamma _ _ _
    _ ≤ dist x (g • y) + dist (g • y) ((g * d) • z) := dist_triangle _ _ _
    _ = orbitDistance Gamma x y + orbitDistance Gamma y z := by
      rw [mul_smul, (deck_isometry Gamma g).dist_eq, ← hg, ← hd]

theorem orbit_zero_iff (Gamma : SurfaceGroup) (z w : ℍ) :
    orbitDistance Gamma z w = 0 ↔ projection Gamma z = projection Gamma w := by
  change Metric.infDist z (MulAction.orbit (Deck Gamma) w) = 0 ↔ _
  rw [← (isClosed_actual_orbit Gamma w).mem_iff_infDist_zero ⟨w, MulAction.mem_orbit_self w⟩]
  change z ∈ MulAction.orbit (Deck Gamma) w ↔
    Quotient.mk (MulAction.orbitRel (Deck Gamma) ℍ) z = Quotient.mk _ w
  rw [Quotient.eq, MulAction.orbitRel_apply]

theorem quotient_comm (Gamma : SurfaceGroup) (x y : OrbitSurface Gamma) :
    quotientDistance Gamma x y = quotientDistance Gamma y x := by
  obtain ⟨z, rfl⟩ := projection_surjective Gamma x
  obtain ⟨w, rfl⟩ := projection_surjective Gamma y
  exact orbit_comm Gamma z w

theorem quotient_triangle (Gamma : SurfaceGroup) (x y z : OrbitSurface Gamma) :
    quotientDistance Gamma x z ≤ quotientDistance Gamma x y + quotientDistance Gamma y z := by
  obtain ⟨u, rfl⟩ := projection_surjective Gamma x
  obtain ⟨v, rfl⟩ := projection_surjective Gamma y
  obtain ⟨w, rfl⟩ := projection_surjective Gamma z
  exact orbit_triangle Gamma u v w

theorem quotient_zero_iff (Gamma : SurfaceGroup) (x y : OrbitSurface Gamma) :
    quotientDistance Gamma x y = 0 ↔ x = y := by
  obtain ⟨z, rfl⟩ := projection_surjective Gamma x
  obtain ⟨w, rfl⟩ := projection_surjective Gamma y
  exact orbit_zero_iff Gamma z w

theorem native_open_iff (Gamma : SurfaceGroup) (s : Set (OrbitSurface Gamma)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, quotientDistance Gamma x y < r → y ∈ s := by
  rw [← (isOpenQuotientMap_projection Gamma).isQuotientMap.isOpen_preimage]
  constructor
  · intro hs x hx
    obtain ⟨z, rfl⟩ := projection_surjective Gamma x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs z hx
    refine ⟨r, hr, ?_⟩
    intro y hy
    obtain ⟨w, rfl⟩ := projection_surjective Gamma y
    obtain ⟨g, hg⟩ := orbit_minimum Gamma z w
    have hgw : g • w ∈ Metric.ball z r := by
      change dist (g • w) z < r
      rwa [dist_comm, ← hg]
    have hm := hball hgw
    change projection Gamma (g • w) ∈ s at hm
    simpa only [projection_smul] using hm
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, hball⟩ := hs (projection Gamma z) hz
    refine ⟨r, hr, ?_⟩
    intro w hw
    exact hball (projection Gamma w) ((orbit_le_dist Gamma z w).trans_lt
      (by simpa only [Metric.mem_ball, dist_comm] using hw))

/-- The exact original formula becomes a metric while retaining the native
quotient topology definitionally. No new ordinary interface parameter. -/
@[instance_reducible] def nativeMetric (Gamma : SurfaceGroup) : MetricSpace (OrbitSurface Gamma) :=
  MetricSpace.ofDistTopology (quotientDistance Gamma) (quotientDistance_self Gamma)
    (quotient_comm Gamma) (quotient_triangle Gamma) (native_open_iff Gamma)
    (fun x y h => (quotient_zero_iff Gamma x y).mp h)

theorem nativeMetric_topology (Gamma : SurfaceGroup) :
    (nativeMetric Gamma).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (OrbitSurface Gamma)) := rfl

theorem nativeMetric_distance (Gamma : SurfaceGroup) (x y : OrbitSurface Gamma) :
    let := nativeMetric Gamma
    dist x y = quotientDistance Gamma x y := rfl

theorem projection_oneLipschitz (Gamma : SurfaceGroup) :
    let := nativeMetric Gamma
    LipschitzWith 1 (projection Gamma) := by
  let := nativeMetric Gamma
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change orbitDistance Gamma z w ≤ (1 : ℝ) * dist z w
  simpa only [one_mul] using orbit_le_dist Gamma z w

end WP.V5.Local.ConformalWitness.ShortNetwork
