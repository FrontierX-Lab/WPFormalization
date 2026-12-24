import Papers.WP.Proof.Geometry.HyperbolicMetricSeparation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The descended Poincaré metric on the actual orbit surface

For a discrete subgroup of `SL(2, ℝ)` the distance on the existing orbit surface
is the minimum of `dist z (γ • w)` over elements of the subgroup. The metric is
constructed on the same carrier and with the same topology and Borel structure
as `HyperbolicModel.OrbitSurface`; no unspecified metric is supplied as a field.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Topology Metric

namespace WP.Geometry.HyperbolicModel.OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

/-- Distance from a representative to the other representative's actual orbit. -/
def orbitDistance (z w : ℍ) : ℝ := Metric.infDist z (MulAction.orbit Γ w)

theorem orbitDistance_nonneg (z w : ℍ) : 0 ≤ orbitDistance Γ z w :=
  Metric.infDist_nonneg

theorem orbitDistance_le_translate (z w : ℍ) (γ : Γ) :
    orbitDistance Γ z w ≤ dist z (γ • w) :=
  Metric.infDist_le_dist_of_mem (MulAction.mem_orbit _ _)

theorem orbitDistance_le_dist (z w : ℍ) : orbitDistance Γ z w ≤ dist z w := by
  simpa using orbitDistance_le_translate Γ z w 1

@[simp] theorem orbitDistance_self (z : ℍ) : orbitDistance Γ z z = 0 :=
  Metric.infDist_zero_of_mem (MulAction.mem_orbit_self z)

@[simp] theorem orbitDistance_smul_right (z w : ℍ) (γ : Γ) :
    orbitDistance Γ z (γ • w) = orbitDistance Γ z w := by
  simp only [orbitDistance, MulAction.orbit_smul]

@[simp] theorem orbitDistance_smul_left (z w : ℍ) (γ : Γ) :
    orbitDistance Γ (γ • z) w = orbitDistance Γ z w := by
  have h := Metric.infDist_image (isometry_action Γ γ) (x := z)
    (t := MulAction.orbit Γ w)
  have ho : (fun a : ℍ => γ • a) '' MulAction.orbit Γ w = MulAction.orbit Γ w :=
    MulAction.smul_orbit γ w
  simpa only [ho, orbitDistance] using h

private theorem orbitDistance_le_swap (z w : ℍ) :
    orbitDistance Γ z w ≤ orbitDistance Γ w z := by
  apply (Metric.le_infDist ⟨z, MulAction.mem_orbit_self z⟩).mpr
  rintro _ ⟨γ, rfl⟩
  calc
    orbitDistance Γ z w ≤ dist z (γ⁻¹ • w) := orbitDistance_le_translate Γ _ _ _
    _ = dist (γ • z) w := by
      simpa only [smul_inv_smul] using ((isometry_action Γ γ).dist_eq z (γ⁻¹ • w)).symm
    _ = dist w (γ • z) := dist_comm _ _

theorem orbitDistance_comm (z w : ℍ) : orbitDistance Γ z w = orbitDistance Γ w z :=
  le_antisymm (orbitDistance_le_swap Γ z w) (orbitDistance_le_swap Γ w z)

section Discrete

variable [DiscreteTopology Γ]

theorem isClosed_orbit (w : ℍ) : IsClosed (MulAction.orbit Γ w) := by
  have h : MulAction.orbit Γ w = projection Γ ⁻¹' {projection Γ w} := by
    ext z
    change z ∈ MulAction.orbit Γ w ↔
      Quotient.mk (MulAction.orbitRel Γ ℍ) z = Quotient.mk _ w
    rw [Quotient.eq, MulAction.orbitRel_apply]
  rw [h]
  exact isClosed_singleton.preimage (continuous_projection Γ)

/-- Properness of the upper half-plane ensures that the infimum is attained. -/
theorem exists_orbitDistance_eq_dist (z w : ℍ) :
    ∃ γ : Γ, orbitDistance Γ z w = dist z (γ • w) := by
  obtain ⟨v, hv, hdist⟩ := (isClosed_orbit Γ w).exists_infDist_eq_dist
    ⟨w, MulAction.mem_orbit_self w⟩ z
  obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp hv
  exact ⟨γ, hdist⟩

theorem orbitDistance_triangle (x y z : ℍ) :
    orbitDistance Γ x z ≤ orbitDistance Γ x y + orbitDistance Γ y z := by
  obtain ⟨γ, hγ⟩ := exists_orbitDistance_eq_dist Γ x y
  obtain ⟨δ, hδ⟩ := exists_orbitDistance_eq_dist Γ y z
  calc
    orbitDistance Γ x z ≤ dist x ((γ * δ) • z) := orbitDistance_le_translate Γ _ _ _
    _ ≤ dist x (γ • y) + dist (γ • y) ((γ * δ) • z) := dist_triangle _ _ _
    _ = orbitDistance Γ x y + orbitDistance Γ y z := by
      rw [mul_smul, (isometry_action Γ γ).dist_eq, ← hγ, ← hδ]

theorem orbitDistance_eq_zero_iff (z w : ℍ) :
    orbitDistance Γ z w = 0 ↔ projection Γ z = projection Γ w := by
  change Metric.infDist z (MulAction.orbit Γ w) = 0 ↔ _
  rw [← (isClosed_orbit Γ w).mem_iff_infDist_zero ⟨w, MulAction.mem_orbit_self w⟩]
  change z ∈ MulAction.orbit Γ w ↔
    Quotient.mk (MulAction.orbitRel Γ ℍ) z = Quotient.mk _ w
  rw [Quotient.eq, MulAction.orbitRel_apply]

/-- The quotient distance, defined independently of representatives. -/
def quotientDistance (x y : OrbitSurface Γ) : ℝ :=
  Quotient.liftOn₂ x y (orbitDistance Γ) (by
    intro z w z' w' hz hw
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    obtain ⟨δ, rfl⟩ := MulAction.mem_orbit_iff.mp hw
    rw [orbitDistance_smul_left, orbitDistance_smul_right])

omit [DiscreteTopology Γ] in
@[simp] theorem quotientDistance_projection (z w : ℍ) :
    quotientDistance Γ (projection Γ z) (projection Γ w) = orbitDistance Γ z w := rfl

omit [DiscreteTopology Γ] in
theorem quotientDistance_self (x : OrbitSurface Γ) : quotientDistance Γ x x = 0 := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  exact orbitDistance_self Γ z

omit [DiscreteTopology Γ] in
theorem quotientDistance_comm (x y : OrbitSurface Γ) :
    quotientDistance Γ x y = quotientDistance Γ y x := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  obtain ⟨w, rfl⟩ := projection_surjective Γ y
  exact orbitDistance_comm Γ z w

theorem quotientDistance_triangle (x y z : OrbitSurface Γ) :
    quotientDistance Γ x z ≤ quotientDistance Γ x y + quotientDistance Γ y z := by
  obtain ⟨u, rfl⟩ := projection_surjective Γ x
  obtain ⟨v, rfl⟩ := projection_surjective Γ y
  obtain ⟨w, rfl⟩ := projection_surjective Γ z
  exact orbitDistance_triangle Γ u v w

theorem quotientDistance_eq_zero_iff (x y : OrbitSurface Γ) :
    quotientDistance Γ x y = 0 ↔ x = y := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  obtain ⟨w, rfl⟩ := projection_surjective Γ y
  exact orbitDistance_eq_zero_iff Γ z w

theorem isOpen_iff_quotientDistance (s : Set (OrbitSurface Γ)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, quotientDistance Γ x y < r → y ∈ s := by
  rw [← (isOpenQuotientMap_projection Γ).isQuotientMap.isOpen_preimage]
  constructor
  · intro hs x hx
    obtain ⟨z, rfl⟩ := projection_surjective Γ x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs z hx
    refine ⟨r, hr, ?_⟩
    intro y hy
    obtain ⟨w, rfl⟩ := projection_surjective Γ y
    change orbitDistance Γ z w < r at hy
    obtain ⟨γ, hγ⟩ := exists_orbitDistance_eq_dist Γ z w
    have hγw : γ • w ∈ Metric.ball z r := by
      change dist (γ • w) z < r
      rwa [dist_comm, ← hγ]
    have hmem := hball hγw
    change projection Γ (γ • w) ∈ s at hmem
    simpa only [projection_smul] using hmem
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, hball⟩ := hs (projection Γ z) hz
    refine ⟨r, hr, ?_⟩
    intro w hw
    apply hball
    exact (orbitDistance_le_dist Γ z w).trans_lt
      (by simpa only [Metric.mem_ball, dist_comm] using hw)

/-- The Poincaré orbit metric. Its topology is definitionally the existing
quotient topology, so the Borel measurable structure is unchanged. -/
instance instMetricSpace : MetricSpace (OrbitSurface Γ) :=
  MetricSpace.ofDistTopology (quotientDistance Γ) (quotientDistance_self Γ)
    (quotientDistance_comm Γ) (quotientDistance_triangle Γ) (isOpen_iff_quotientDistance Γ)
    (fun x y h => (quotientDistance_eq_zero_iff Γ x y).mp h)

/-- The exact physical-distance normalization of the descended metric. -/
theorem dist_projection (z w : ℍ) :
    dist (projection Γ z) (projection Γ w) = Metric.infDist z (MulAction.orbit Γ w) := rfl

theorem exists_dist_projection_eq (z w : ℍ) :
    ∃ γ : Γ, dist (projection Γ z) (projection Γ w) = dist z (γ • w) :=
  exists_orbitDistance_eq_dist Γ z w

theorem dist_projection_le (z w : ℍ) :
    dist (projection Γ z) (projection Γ w) ≤ dist z w :=
  orbitDistance_le_dist Γ z w

/-- Every quotient ball is exactly the image of the same-radius upstairs ball. -/
theorem image_ball_projection (z : ℍ) (r : ℝ) :
    projection Γ '' Metric.ball z r = Metric.ball (projection Γ z) r := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (dist_projection_le Γ w z).trans_lt hw
  · intro hx
    obtain ⟨w, rfl⟩ := projection_surjective Γ x
    obtain ⟨γ, hγ⟩ := exists_dist_projection_eq Γ z w
    refine ⟨γ • w, ?_, projection_smul Γ γ w⟩
    change dist (γ • w) z < r
    rw [dist_comm, ← hγ]
    simpa only [Metric.mem_ball, dist_comm] using hx

/-- Closed balls also lift with their exact radius: the orbit distance is a
minimum, not merely an unattained infimum. -/
theorem image_closedBall_projection (z : ℍ) (r : ℝ) :
    projection Γ '' Metric.closedBall z r = Metric.closedBall (projection Γ z) r := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (dist_projection_le Γ w z).trans hw
  · intro hx
    obtain ⟨w, rfl⟩ := projection_surjective Γ x
    obtain ⟨γ, hγ⟩ := exists_dist_projection_eq Γ z w
    refine ⟨γ • w, ?_, projection_smul Γ γ w⟩
    change dist (γ • w) z ≤ r
    rw [dist_comm, ← hγ]
    simpa only [Metric.mem_closedBall, dist_comm] using hx

instance instProperSpace : ProperSpace (OrbitSurface Γ) where
  isCompact_closedBall x r := by
    obtain ⟨z, rfl⟩ := projection_surjective Γ x
    rw [← image_closedBall_projection Γ z r]
    exact (isCompact_closedBall z r).image (continuous_projection Γ)

/-- For a free discrete action the actual quotient projection is locally an
isometry for the constructed metric. -/
theorem exists_ball_projection_isometry [IsCancelSMul Γ ℍ] (z : ℍ) :
    ∃ r > 0, Isometry (fun x : Metric.ball z r => projection Γ (x : ℍ)) := by
  obtain ⟨r, hr, hsep⟩ := exists_ball_dist_lt_translate Γ z
  refine ⟨r, hr, Isometry.of_dist_eq ?_⟩
  intro x y
  obtain ⟨γ, hγ⟩ := exists_dist_projection_eq Γ x y
  have heq : γ = 1 := by
    by_contra hne
    have hlt := hsep x x.property y y.property γ hne
    rw [← hγ] at hlt
    exact (not_lt_of_ge (dist_projection_le Γ x y)) hlt
  simpa only [heq, one_smul, Subtype.dist_eq] using hγ

end Discrete

end WP.Geometry.HyperbolicModel.OrbitSurface
