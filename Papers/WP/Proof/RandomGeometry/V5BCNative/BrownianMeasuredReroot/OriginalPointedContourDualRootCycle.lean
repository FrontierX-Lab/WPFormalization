import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualOrbitCore
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexCycles

/-! Apply the finite dual orbit argument to the actual successor
rotation and its original vertex fibers. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
variable (r : Option V)

local notation "DD" => RepointedDescendingDart c r
private theorem actualOrbit (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
    (d e : Dart n) (he : c.dartVertex d = c.dartVertex e) :
    ∃ k, (((c.vertexRotation p) : Dart n → Dart n)^[k]) d = e :=
  (c.vertexRotation_orbit_iff_dartVertex p m hN hV d e).mpr he

/-- The periodic dual states lie around the actual new point. -/
theorem dualNext_periodic_at_point (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
    (d : DD) {period : ℕ} (hn : 0 < period)
    (hp : Function.IsPeriodicPt (c.dualNext p r) period d) :
    c.dartVertex (dartFlip d.val) = r :=
  c.dualNext_periodic_at_point_of_orbits p r (actualOrbit c p m hN hV) d hn hp

/-- Every split face reaches the actual new distinguished vertex. -/
theorem dualNext_reaches_point (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1) (d : DD) :
    ∃ k, c.dartVertex (dartFlip ((((c.dualNext p r)^[k]) d).val)) = r :=
  c.dualNext_reaches_point_of_orbits p r (actualOrbit c p m hN hV) d

/-- The actual new point's incoming darts form the unique dual cycle. -/
theorem dualNext_point_cycle (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1) (d e : DD)
    (hd : c.dartVertex (dartFlip d.val) = r) (he : c.dartVertex (dartFlip e.val) = r) :
    ∃ k, ((c.dualNext p r)^[k]) d = e :=
  c.dualNext_point_cycle_of_orbits p r (actualOrbit c p m hN hV) d e hd he

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
