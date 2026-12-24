import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleHarmonic

/-! The fibre Laplacian of geodesic curvature computes the polarized Beltrami pairing. -/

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


theorem mixed_right_second (h : Equation z f x) (s t : E × E) :
    dz (mirror z) (dz s (mixed z t f)) x =
      area f x * (dz s f x * dz (mirror t) f x + mixed s t f x) := by
  have he : dz (mirror z) (mixed z t f) =ᶠ[𝓝 x] dz (mirror t) (area f) :=
    h.near.mono fun _ hy => (hy.bar_mixed _).trans (dz_exp _ hy.smooth).symm
  rw [dz_comm _ s (mixed_smooth h.smooth _ _), dz_congr he]
  exact dz_exp_again s (mirror t) h.1

theorem geo_first (h : Equation z f x) (s t : E × E) :
    dz z (geo z s t f) x =
      dz s (mixed z t f) x + (dz z (lift z s f) x * mixed z t f x +
        lift z s f x * dz z (mixed z t f) x) := by
  rw [geo, dz_add _ (mixed_smooth h.smooth _ _) (g := lift z s f * mixed z t f)
    ((lift_smooth h.smooth _ _).mul (mixed_smooth h.smooth _ _)),
    dz_mul _ (lift_smooth h.smooth _ _) (mixed_smooth h.smooth _ _)]
  exact congrArg (· + _) (dz_comm z s (dz_smooth h.smooth _))

theorem laplacian (h : Equation z f x) (s t : E × E) :
    mixed z z (geo z s t f) x =
      area f x * (geo z s t f x - mu z s f x * conj (mu z t f x)) := by
  let a := lift z s f
  let q := mixed z t f
  have ha := lift_smooth h.smooth z s
  have hq := mixed_smooth h.smooth z t
  have hb : SmoothAt (dz z a * q) x := (dz_smooth ha z).mul hq
  have hc : SmoothAt (a * dz z q) x := ha.mul (dz_smooth hq z)
  have he : dz z (geo z s t f) =ᶠ[𝓝 x]
      dz s q + (dz z a * q + a * dz z q) :=
    h.near.mono fun _ hy => hy.geo_first s t
  rw [mixed, dz_comm _ _ (geo_smooth h.smooth z s t), dz_congr he, dz_add _ (dz_smooth hq s)
    (g := dz z a * q + a * dz z q) (hb.add hc), dz_add _ hb hc,
    dz_mul _ (dz_smooth ha _) hq, dz_mul _ ha (dz_smooth hq _)]
  rw [h.mixed_right_second s t, h.mixed_right_second z t, h.bar_lift, h.dz_lift,
    h.bar_mixed, h.dz_mixed_right]
  simp only [geo,Pi.add_apply,Pi.mul_apply,mu]
  ring

theorem pairing (h : Equation z f x) (s t : E × E) :
    area f x * (mu z s f x * conj (mu z t f x)) =
      area f x * geo z s t f x - mixed z z (geo z s t f) x := by
  rw [h.laplacian]
  ring

theorem norm_square (h : Equation z f x) (s : E × E) :
    geo z s s f x - mixed z z (geo z s s f) x / area f x = Complex.normSq (mu z s f x) := by
  rw [h.laplacian, mul_div_cancel_left₀ _ (area_ne f x), sub_sub_cancel,
    Complex.mul_conj]

end Equation

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
