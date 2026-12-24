import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCalculus

/-! The horizontal lift for the metric whose log density satisfies the curvature equation. -/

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


def mixed (s t : E × E) (f : E → ℂ) : E → ℂ := dz s (dz (mirror t) f)

def area (f : E → ℂ) : E → ℂ := fun y => Complex.exp (f y)

def lift (z s : E × E) (f : E → ℂ) : E → ℂ := -mixed s z f / area f

def geo (z s t : E × E) (f : E → ℂ) : E → ℂ := mixed s t f + lift z s f * mixed z t f

def mu (z s : E × E) (f : E → ℂ) : E → ℂ := dz (mirror z) (lift z s f)

def Equation (z : E × E) (f : E → ℂ) (x : E) : Prop :=
  (∀ᶠ y in 𝓝 x, SmoothAt f y) ∧ cc f =ᶠ[𝓝 x] f ∧ mixed z z f =ᶠ[𝓝 x] area f

variable {f : E → ℂ} {x : E} {z : E × E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem area_ne (f : E → ℂ) (x : E) : area f x ≠ 0 := Complex.exp_ne_zero _

theorem mixed_smooth (hf : SmoothAt f x) (s t : E × E) : SmoothAt (mixed s t f) x :=
  dz_smooth (dz_smooth hf _) _

theorem lift_smooth (hf : SmoothAt f x) (z s : E × E) : SmoothAt (lift z s f) x :=
  by
    have ha : SmoothAt (area f) x := exp_smooth hf
    rw [lift,div_eq_mul_inv]
    exact (mixed_smooth hf s z).neg.mul (ha.inv (area_ne _ _))

theorem geo_smooth (hf : SmoothAt f x) (z s t : E × E) : SmoothAt (geo z s t f) x :=
  (mixed_smooth hf s t).add ((lift_smooth hf z s).mul (mixed_smooth hf z t))

theorem lift_eq (z s : E × E) (f : E → ℂ) :
    lift z s f * area f = -mixed s z f := by
  funext y
  exact div_mul_cancel₀ _ (area_ne f y)

theorem mixed_cc (hf : ∀ᶠ y in 𝓝 x, SmoothAt f y) (h : cc f =ᶠ[𝓝 x] f) (s t : E × E) :
    conj (mixed s t f x) = mixed t s f x := by
  have he : dz t f =ᶠ[𝓝 x] cc (dz (mirror t) f) := by
    filter_upwards [dz_germ t h,hf] with y hy hy'
    rw [← hy]
    exact dz_cc t hy'
  have hc := dz_cc (mirror s) (dz_smooth hf.self_of_nhds (mirror t))
  rw [mirror_mirror] at hc
  exact hc.symm.trans ((dz_congr he.symm _).trans (dz_comm _ _ hf.self_of_nhds))

namespace Equation

theorem near (h : Equation z f x) : ∀ᶠ y in 𝓝 x, Equation z f y :=
  (eventually_eventually_nhds.mpr h.1).and
    (h.2.1.eventuallyEq_nhds.and h.2.2.eventuallyEq_nhds)

theorem smooth (h : Equation z f x) : SmoothAt f x := h.1.self_of_nhds

theorem density_cc (h : Equation z f x) : conj (area f x) = area f x := by
  rw [← h.2.2.self_of_nhds, mixed_cc h.1 h.2.1]

theorem lift_cc (h : Equation z f x) (s : E × E) :
    conj (lift z s f x) * area f x = -mixed z s f x := by
  have he := congrArg (conj : ℂ → ℂ) (congrFun (lift_eq z s f) x)
  simp only [Pi.mul_apply,Pi.neg_apply,map_mul,map_neg,h.density_cc,mixed_cc h.1 h.2.1] at he
  exact he

theorem dz_mixed (h : Equation z f x) (s : E × E) :
    dz z (mixed s z f) x = area f x * dz s f x := by
  rw [mixed,dz_comm z s (dz_smooth h.smooth _)]
  exact (dz_congr h.2.2 s).trans (dz_exp s h.smooth)

theorem bar_mixed (h : Equation z f x) (s : E × E) :
    dz (mirror z) (mixed z s f) x = area f x * dz (mirror s) f x := by
  have he : dz (mirror z) (dz (mirror s) f) =ᶠ[𝓝 x] dz (mirror s) (dz (mirror z) f) :=
    h.1.mono fun _ hy => dz_comm _ _ hy
  rw [mixed,dz_comm _ z (dz_smooth h.smooth _),dz_congr he,dz_comm z _ (dz_smooth h.smooth _)]
  exact (dz_congr h.2.2 _).trans (dz_exp _ h.smooth)

end Equation

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
