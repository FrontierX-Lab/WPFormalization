import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleHolomorphic

/-! The pullback of the half-plane metric satisfies the Liouville equation. -/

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



variable {f g : E → ℂ} {x : E} {z : E × E}

theorem solve_metric {a b d w : ℂ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : a * (d * d) = -2 * w)
    (k : (a ^ 2 * b) * (d * d) ^ 2 + a ^ 2 * (w * d ^ 2 + d ^ 2 * w) = 0) :
    b = a := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hd))
  linear_combination k - a ^ 2 * d ^ 2 * h

theorem metric_equation (hf : ∀ᶠ y in 𝓝 x, SmoothAt f y)
    (hg : ∀ᶠ y in 𝓝 x, SmoothAt g y) (hh : dz (mirror z) g =ᶠ[𝓝 x] 0)
    (hn : (g - cc g) x ≠ 0)
    (he : area f * ((g - cc g) * (g - cc g)) =ᶠ[𝓝 x]
      (fun _ => (-2 : ℂ)) * (dz z g * cc (dz z g))) :
    mixed z z f x = area f x := by
  have huv : ∀ᶠ y in 𝓝 x, SmoothAt (g - cc g) y :=
    hg.mono fun _ h => h.sub (smooth_cc h)
  have hd : ∀ᶠ y in 𝓝 x, SmoothAt (dz z g) y := hg.mono fun _ h => dz_smooth h _
  have hw : ∀ᶠ y in 𝓝 x, SmoothAt (dz z g * cc (dz z g)) y :=
    hd.mono fun _ h => h.mul (smooth_cc h)
  have h₂ : ∀ᶠ y in 𝓝 x, SmoothAt ((g - cc g) * (g - cc g)) y :=
    huv.mono fun _ h => h.mul h
  have ha : ∀ᶠ y in 𝓝 x, SmoothAt (area f) y := hf.mono fun _ h => exp_smooth h
  have hc : ∀ᶠ y in 𝓝 x, SmoothAt (fun _ => (-2 : ℂ)) y :=
    Eventually.of_forall fun _ => contDiffAt_const
  have h := numerator_congr (z := z) he
  rw [numerator_mul z ha h₂,numerator_mul z huv huv,numerator_mul z hc hw,
    numerator_const,numerator_exp z hf,numerator_height hh hg,
    numerator_hol (derivative_hol hh hg) hd,zero_mul,mul_zero,add_zero,Pi.mul_apply] at h
  exact solve_metric (area_ne _ _) hn (w := dz z g x * conj (dz z g x)) he.self_of_nhds h

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
