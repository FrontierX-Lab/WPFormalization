import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleProduct

/-! Holomorphic factors and the imaginary part of a developing coordinate. -/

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

theorem smooth_cc (h : SmoothAt f x) : SmoothAt (cc f) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x h

theorem mixed_hol (h : dz (mirror z) f =ᶠ[𝓝 x] 0) : mixed z z f x = 0 := by
  rw [mixed,dz_congr h]
  simp [dz,rd]

theorem mixed_anti (h : dz z f =ᶠ[𝓝 x] 0) (hs : SmoothAt f x) : mixed z z f x = 0 := by
  rw [mixed,dz_comm _ _ hs,dz_congr h]
  simp [dz,rd]

theorem derivative_hol (h : dz (mirror z) f =ᶠ[𝓝 x] 0)
    (hs : ∀ᶠ y in 𝓝 x, SmoothAt f y) : dz (mirror z) (dz z f) =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.eventuallyEq_nhds,hs] with y hy ht
  rw [dz_comm _ _ ht]
  exact mixed_hol hy

theorem conjugate_anti (h : dz (mirror z) f =ᶠ[𝓝 x] 0)
    (hs : ∀ᶠ y in 𝓝 x, SmoothAt f y) : dz z (cc f) =ᶠ[𝓝 x] 0 := by
  filter_upwards [h,hs] with y hy ht
  rw [dz_cc _ ht,hy,Pi.zero_apply,map_zero]

theorem numerator_hol (h : dz (mirror z) f =ᶠ[𝓝 x] 0)
    (hs : ∀ᶠ y in 𝓝 x, SmoothAt f y) :
    logNumerator z (f * cc f) x = 0 := by
  have k := conjugate_anti h hs
  have hs' := hs.mono fun _ ht => smooth_cc ht
  rw [numerator_mul z hs hs',logNumerator,logNumerator,mixed_hol h,
    mixed_anti k hs'.self_of_nhds,h.self_of_nhds,k.self_of_nhds]
  simp

theorem numerator_height (h : dz (mirror z) f =ᶠ[𝓝 x] 0)
    (hs : ∀ᶠ y in 𝓝 x, SmoothAt f y) :
    logNumerator z (f - cc f) x = dz z f x * conj (dz z f x) := by
  have k := conjugate_anti h hs
  have H := hs.self_of_nhds
  have K := smooth_cc H
  have he : dz (mirror z) (f - cc f) =ᶠ[𝓝 x] dz (mirror z) f - dz (mirror z) (cc f) :=
    hs.mono fun _ ht => dz_sub _ ht (smooth_cc ht)
  rw [logNumerator,mixed,dz_congr he,dz_sub _ (dz_smooth H _) (dz_smooth K _),
    dz_sub z H K,dz_sub (mirror z) H K]
  have h₁ := mixed_hol h
  have h₂ := mixed_anti k K
  unfold mixed at h₁ h₂
  rw [h₁,h₂,k.self_of_nhds,h.self_of_nhds,dz_cc _ H,mirror_mirror]
  simp

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
