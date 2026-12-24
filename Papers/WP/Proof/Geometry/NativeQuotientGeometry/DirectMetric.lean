import Papers.WP.Proof.Local.Representation.QuotientArea
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion

/-! Metric properties of the original PSL quotient follow directly from the
proper action on the upper half-plane. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.NativeQuotient

open WP.V5.Local WP.V5.Local.Representation

theorem nativeOrbit_t2 (Γ : SurfaceGroup) : T2Space (OrbitSurface Γ) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  exact inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (Deck Γ) ℍ))

private theorem deck_isometry (Γ : SurfaceGroup) (a : Deck Γ) :
    Isometry (fun z : ℍ => a • z) := isometry_smul ℍ (a : PSL2)

private theorem orbitDistance_le_translate (Γ : SurfaceGroup) (z w : ℍ) (a : Deck Γ) :
    orbitDistance Γ z w ≤ dist z (a • w) :=
  Metric.infDist_le_dist_of_mem (MulAction.mem_orbit _ _)

private theorem orbitDistance_le_dist (Γ : SurfaceGroup) (z w : ℍ) :
    orbitDistance Γ z w ≤ dist z w := by
  simpa only [one_smul] using orbitDistance_le_translate Γ z w 1

private theorem orbitDistance_le_swap (Γ : SurfaceGroup) (z w : ℍ) :
    orbitDistance Γ z w ≤ orbitDistance Γ w z := by
  apply (Metric.le_infDist ⟨z, MulAction.mem_orbit_self z⟩).mpr
  rintro _ ⟨a, rfl⟩
  calc
    orbitDistance Γ z w ≤ dist z (a⁻¹ • w) := orbitDistance_le_translate Γ _ _ _
    _ = dist (a • z) w := by
      simpa only [smul_inv_smul] using
        ((deck_isometry Γ a).dist_eq z (a⁻¹ • w)).symm
    _ = dist w (a • z) := dist_comm _ _

private theorem isClosed_orbit (Γ : SurfaceGroup) (w : ℍ) :
    IsClosed (MulAction.orbit (Deck Γ) w) := by
  let : T2Space (OrbitSurface Γ) := nativeOrbit_t2 Γ
  have h : MulAction.orbit (Deck Γ) w = projection Γ ⁻¹' {projection Γ w} := by
    ext z
    change z ∈ MulAction.orbit (Deck Γ) w ↔ projection Γ z = projection Γ w
    rw [eq_comm, projection_eq_iff, MulAction.mem_orbit_iff]
  rw [h]
  exact isClosed_singleton.preimage (continuous_projection Γ)

theorem exists_orbitDistance_eq_dist (Γ : SurfaceGroup) (z w : ℍ) :
    ∃ a : Deck Γ, orbitDistance Γ z w = dist z (a • w) := by
  obtain ⟨v, hv, hdist⟩ := (isClosed_orbit Γ w).exists_infDist_eq_dist
    ⟨w, MulAction.mem_orbit_self w⟩ z
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hv
  exact ⟨a, hdist⟩

theorem native_quotientDistance_symm (Γ : SurfaceGroup) (x y : OrbitSurface Γ) :
    quotientDistance Γ x y = quotientDistance Γ y x := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  obtain ⟨w, rfl⟩ := projection_surjective Γ y
  exact le_antisymm (orbitDistance_le_swap Γ z w) (orbitDistance_le_swap Γ w z)

theorem native_quotientDistance_triangle (Γ : SurfaceGroup) (x y z : OrbitSurface Γ) :
    quotientDistance Γ x z ≤ quotientDistance Γ x y + quotientDistance Γ y z := by
  obtain ⟨u, rfl⟩ := projection_surjective Γ x
  obtain ⟨v, rfl⟩ := projection_surjective Γ y
  obtain ⟨w, rfl⟩ := projection_surjective Γ z
  obtain ⟨a, ha⟩ := exists_orbitDistance_eq_dist Γ u v
  obtain ⟨b, hb⟩ := exists_orbitDistance_eq_dist Γ v w
  calc
    orbitDistance Γ u w ≤ dist u ((a*b) • w) := orbitDistance_le_translate Γ _ _ _
    _ ≤ dist u (a • v) + dist (a • v) ((a*b) • w) := dist_triangle _ _ _
    _ = orbitDistance Γ u v + orbitDistance Γ v w := by
      rw [mul_smul, (deck_isometry Γ a).dist_eq, ← ha, ← hb]

theorem native_quotientDistance_eq_zero (Γ : SurfaceGroup) (x y : OrbitSurface Γ) :
    quotientDistance Γ x y = 0 ↔ x = y := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  obtain ⟨w, rfl⟩ := projection_surjective Γ y
  change Metric.infDist z (MulAction.orbit (Deck Γ) w) = 0 ↔ projection Γ z = projection Γ w
  rw [← (isClosed_orbit Γ w).mem_iff_infDist_zero ⟨w, MulAction.mem_orbit_self w⟩,
    eq_comm (a := projection Γ z), projection_eq_iff, MulAction.mem_orbit_iff]

theorem native_isOpen_iff_quotientDistance (Γ : SurfaceGroup) (s : Set (OrbitSurface Γ)) :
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
    obtain ⟨a, ha⟩ := exists_orbitDistance_eq_dist Γ z w
    have haw : a • w ∈ Metric.ball z r := by
      change dist (a • w) z < r
      rwa [dist_comm, ← ha]
    have hm := hball haw
    change projection Γ (a • w) ∈ s at hm
    simpa only [projection_smul] using hm
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, hball⟩ := hs (projection Γ z) hz
    refine ⟨r, hr, ?_⟩
    intro w hw
    apply hball
    exact (orbitDistance_le_dist Γ z w).trans_lt
      (by simpa only [Metric.mem_ball, dist_comm] using hw)

/-- Every ball in the original quotient is the image of the corresponding
closed ball at the identity frame. The representative is chosen by attainment
of distance to the actual, closed deck orbit. -/
theorem native_ambientClosedBall_eq_image (Γ : SurfaceGroup) (r : ℝ) :
    ambientClosedBall Γ r = projection Γ '' closedBall UpperHalfPlane.I r := by
  ext x
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  constructor
  · intro hx
    change orbitDistance Γ UpperHalfPlane.I z ≤ r at hx
    obtain ⟨a, ha⟩ := exists_orbitDistance_eq_dist Γ UpperHalfPlane.I z
    refine ⟨a • z, ?_, projection_smul Γ a z⟩
    rw [mem_closedBall, dist_comm, ← ha]
    exact hx
  · rintro ⟨w, hw, hEq⟩
    rw [← hEq]
    change orbitDistance Γ UpperHalfPlane.I w ≤ r
    exact (orbitDistance_le_dist Γ _ _).trans (by simpa only [mem_closedBall, dist_comm] using hw)

end WP.V5.Stage1.NativeQuotient
