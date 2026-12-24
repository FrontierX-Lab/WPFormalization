import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanUniformizing

/-! A denominator-free formula for the mixed derivative of a log density. -/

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

def logNumerator (z : E × E) (f : E → ℂ) (x : E) :=
  f x * mixed z z f x - dz z f x * dz (mirror z) f x

theorem numerator_congr (h : f =ᶠ[𝓝 x] g) :
    logNumerator z f x = logNumerator z g x := by
  rw [logNumerator,logNumerator,mixed,mixed,h.self_of_nhds,dz_congr (dz_germ _ h),
    dz_congr h,dz_congr h]

theorem numerator_mul (z : E × E) (hf : ∀ᶠ y in 𝓝 x, SmoothAt f y)
    (hg : ∀ᶠ y in 𝓝 x, SmoothAt g y) :
    logNumerator z (f * g) x =
      logNumerator z f x * g x ^ 2 + f x ^ 2 * logNumerator z g x := by
  have he : dz (mirror z) (f * g) =ᶠ[𝓝 x]
      (dz (mirror z) f * g + f * dz (mirror z) g) :=
    (hf.and hg).mono fun _ hy => dz_mul _ hy.1 hy.2
  have h := hf.self_of_nhds
  have k := hg.self_of_nhds
  have h' := dz_smooth h (mirror z)
  have k' := dz_smooth k (mirror z)
  have a : SmoothAt (dz (mirror z) f * g) x := h'.mul k
  have b : SmoothAt (f * dz (mirror z) g) x := h.mul k'
  unfold logNumerator mixed
  rw [dz_congr he,dz_add z a b,dz_mul z h' k,dz_mul z h k',
    dz_mul z h k,dz_mul (mirror z) h k,Pi.mul_apply]
  ring

theorem numerator_exp (z : E × E) (hf : ∀ᶠ y in 𝓝 x, SmoothAt f y) :
    logNumerator z (area f) x = area f x ^ 2 * mixed z z f x := by
  have h := hf.self_of_nhds
  unfold logNumerator mixed area
  rw [dz_exp_again z _ hf,dz_exp z h,dz_exp (mirror z) h]
  ring

theorem numerator_neg (z : E × E) (f : E → ℂ) (x : E) :
    logNumerator z (-f) x = logNumerator z f x := by
  have he : dz (mirror z) (-f) = -dz (mirror z) f := funext fun _ => dz_neg _ _
  unfold logNumerator mixed
  rw [he,dz_neg,dz_neg,Pi.neg_apply,Pi.neg_apply]
  ring

theorem numerator_const (z : E × E) (c : ℂ) (x : E) :
    logNumerator z (fun _ => c) x = 0 := by
  have he (v : E × E) (k : ℂ) : dz v (fun _ => k) = (fun _ => 0) := by
    funext y
    simp [dz,rd]
  rw [logNumerator,mixed,he,he,he]
  simp

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
