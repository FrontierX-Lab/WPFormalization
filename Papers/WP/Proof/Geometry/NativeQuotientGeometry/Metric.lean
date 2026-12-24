import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeQuotient
open Set Metric Topology
open WP.V5.Local WP.V5.Local.Representation

theorem quotientDistance_symm (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (x y : OrbitSurface Γ) : quotientDistance Γ x y = quotientDistance Γ y x := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  obtain ⟨x, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective x
  obtain ⟨y, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective y
  rw [← WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l, ← WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l, dist_comm]

theorem quotientDistance_triangle (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (x y z : OrbitSurface Γ) :
    quotientDistance Γ x z ≤ quotientDistance Γ x y + quotientDistance Γ y z := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  obtain ⟨x, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective x
  obtain ⟨y, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective y
  obtain ⟨z, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective z
  simpa only [← WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l] using dist_triangle x y z

theorem quotientDistance_eq_zero (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (x y : OrbitSurface Γ) : quotientDistance Γ x y = 0 ↔ x = y := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  obtain ⟨x, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective x
  obtain ⟨y, rfl⟩ := (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).surjective y
  rw [← WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l, dist_eq_zero, (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l).injective.eq_iff]

theorem isOpen_iff_quotientDistance (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (s : Set (OrbitSurface Γ)) : IsOpen s ↔
    ∀ x ∈ s, ∃ r > 0, ∀ y, quotientDistance Γ x y < r → y ∈ s := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  let E := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l
  rw [← E.isOpen_preimage, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨u, rfl⟩ := E.surjective x
    obtain ⟨r, hr, hb⟩ := h u hx
    refine ⟨r, hr, ?_⟩
    intro y hy
    obtain ⟨v, rfl⟩ := E.surjective y
    apply hb
    change dist v u < r
    rw [dist_comm, WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l]
    exact hy
  · intro h u hu
    obtain ⟨r, hr, hb⟩ := h (E u) hu
    refine ⟨r, hr, ?_⟩
    intro v hv
    apply hb
    change quotientDistance Γ (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l u)
      (WP.V5.Task2.CriticalMoving.Joint.liftEquiv Γ l v) < r
    rw [← WP.V5.Task2.CriticalMoving.Joint.lift_distance Γ l, dist_comm]
    exact hv

end WP.V5.Stage1.NativeQuotient
