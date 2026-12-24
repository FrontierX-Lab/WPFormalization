import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleLift

/-! The horizontal lift solves the fibrewise harmonic Beltrami equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {f : E → ℂ} {x : E} {z : E × E}

namespace Equation


theorem dz_lift (h : Equation z f x) (s : E × E) :
    dz z (lift z s f) x = -dz s f x - lift z s f x * dz z f x := by
  have he := dz_prod_congr z (lift_smooth h.smooth z s) (show SmoothAt (area f) x from
    exp_smooth h.smooth) (EventuallyEq.of_eq (lift_eq z s f))
  rw [dz_neg, h.dz_mixed, show dz z (area f) x = _ from dz_exp z h.smooth] at he
  apply mul_right_cancel₀ (area_ne f x)
  unfold area at *
  linear_combination -he

theorem bar_lift (h : Equation z f x) (s : E × E) :
    dz (mirror z) (dz z (lift z s f)) x = -mu z s f x * dz z f x := by
  have he : dz z (lift z s f) =ᶠ[𝓝 x] -dz s f - lift z s f * dz z f :=
    h.near.mono fun _ hy => hy.dz_lift s
  have hm : dz (mirror z) (dz z f) x = area f x :=
    (dz_comm _ _ h.smooth).trans h.2.2.self_of_nhds
  rw [dz_congr he,dz_sub _ (f := -dz s f) (g := lift z s f * dz z f)
    (dz_smooth h.smooth _).neg ((lift_smooth h.smooth _ _).mul (dz_smooth h.smooth _)),dz_neg,
    dz_mul _ (lift_smooth h.smooth _ _) (dz_smooth h.smooth _), hm,
    dz_comm _ s h.smooth,show lift z s f x * area f x = _ from congrFun (lift_eq z s f) x]
  change -mixed s z f x - (mu z s f x * dz z f x + -mixed s z f x) = _
  ring

theorem harmonic (h : Equation z f x) (s : E × E) :
    dz z (area f * mu z s f) x = 0 := by
  rw [dz_mul z (show SmoothAt (area f) x from exp_smooth h.smooth)
    (show SmoothAt (mu z s f) x from dz_smooth (lift_smooth h.smooth _ _) _),
    show dz z (area f) x = area f x * dz z f x from dz_exp z h.smooth,
    show dz z (mu z s f) x = _ from (dz_comm _ _ (lift_smooth h.smooth z s)).trans (h.bar_lift s)]
  ring

theorem dz_mixed_right (h : Equation z f x) (s : E × E) :
    dz z (mixed z s f) x =
      dz z f x * mixed z s f x - area f x * conj (mu z s f x) := by
  have hc : SmoothAt (cc (lift z s f)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (lift_smooth h.smooth z s)
  have he : cc (lift z s f) * area f =ᶠ[𝓝 x] -mixed z s f :=
    h.near.mono fun _ hy => hy.lift_cc s
  have ht := dz_prod_congr z hc (show SmoothAt (area f) x from exp_smooth h.smooth) he
  rw [dz_neg, dz_cc _ (lift_smooth h.smooth z s),
    show dz z (area f) x = area f x * dz z f x from dz_exp z h.smooth] at ht
  unfold cc at ht
  unfold mu
  linear_combination -ht - dz z f x * h.lift_cc s

end Equation

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
