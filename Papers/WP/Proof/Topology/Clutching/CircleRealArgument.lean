import Papers.WP.Proof.Topology.Clutching.CircleIntervalDescent

noncomputable section
namespace WP.CircleLift
open Set Topology

theorem normalizedLift_endpoints (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0) :
    angleLift (normalizedLoop g) 0 = angleLift (normalizedLoop g) 1 := by
  rw [angleLift_zero,angleLift_endpoint_eq,h,Int.cast_zero,zero_mul]

/-- The actual real covering lift descends through the original circle endpoint quotient. -/
def normalizedArgument (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0) : C(Circle,ℝ) :=
  circleDescent (angleLift (normalizedLoop g)) (normalizedLift_endpoints g h)

theorem normalizedArgument_lifts (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0)
    (z : Circle) : Circle.exp (normalizedArgument g h z) = g z / g 1 := by
  obtain ⟨t,rfl⟩ := turnLoop_one_surjective z
  rw [normalizedArgument,circleDescent_turnLoop]
  exact angleLift_lifts (normalizedLoop g) t

/-- A continuous argument for the original circle-valued map. The principal argument is
used only at one fixed point, so no continuity of the principal-argument function is assumed. -/
def circleArgument (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0) : C(Circle,ℝ) :=
  ⟨fun z => normalizedArgument g h z + Complex.arg (g 1 : ℂ),
    (normalizedArgument g h).continuous.add continuous_const⟩

theorem circleArgument_lifts (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0)
    (z : Circle) : Circle.exp (circleArgument g h z) = g z := by
  change Circle.exp (normalizedArgument g h z + Complex.arg (g 1 : ℂ)) = g z
  rw [Circle.exp_add,normalizedArgument_lifts,Circle.exp_arg]
  exact div_mul_cancel _ _

end WP.CircleLift
