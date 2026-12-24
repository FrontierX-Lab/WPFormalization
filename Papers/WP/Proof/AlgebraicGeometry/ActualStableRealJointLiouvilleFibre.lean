import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleResidual

/-! Restriction of a relative cover to the base fibre and cancellation of vertical Hessians. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)


omit [NormedSpace ℝ E] in
theorem tsupport_restrict {f : E × ℂ → ℝ} {z : ℂ}
    (hz : z ∈ tsupport (Relative.restrict x f)) : (x, z) ∈ tsupport f := by
  by_contra hn
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (show Tendsto (fun y : ℂ => (x, y)) (𝓝 z) (𝓝 (x, z)) from
      (continuous_const.prodMk continuous_id).tendsto _)
  have hh : Relative.restrict x f =ᶠ[𝓝 z] 0 := he
  exact (notMem_tsupport_iff_eventuallyEq.mpr hh) hz

def fibre : Plane.Cover ι where
  weight i j := Relative.restrict x (C.weight i j)
  smooth i j := (C.smooth i j).comp (contDiff_const.prodMk contDiff_id)
  compact i := by
    have hc : IsCompact (tsupport (C.weight i i)) := C.compact i
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    intro z hz
    exact ⟨(x, z),subset_closure hz,rfl⟩
  unity i z hz := by
    have h := (C.unity i z (tsupport_restrict hz)).comp_tendsto
      (show Tendsto (fun y : ℂ => (x, y)) (𝓝 z) (𝓝 (x, z)) from
        (continuous_const.prodMk continuous_id).tendsto _)
    filter_upwards [h] with w hw
    simpa only [Function.comp_apply,Finset.sum_apply,Relative.restrict,Pi.one_apply] using hw
  change i j := (C.change i j).coord
  holomorphic i j := (C.change i j).hol
  left i j z hz := C.left i j z (tsupport_restrict hz.1) (tsupport_restrict hz.2)
  right i j z hz := C.right i j z (tsupport_restrict hz.1) (tsupport_restrict hz.2)
  move i j z hz := by
    obtain ⟨h₁,h₂⟩ := C.move i j z hz
    have h₃ := h₂.self_of_nhds
    rw [Function.comp_apply,(C.change i j).fibre z hz] at h₃
    rw [(C.change i j).fibre z hz] at h₁
    exact ⟨h₁,h₃⟩

theorem stokes (K : Plane.Cover ι) (g : Plane.Field K) :
    K.integral (fun i => hessian Radial.J (g.val i) 1 Complex.I) = 0 := by
  let f : Plane.Field K := ⟨fun _ _ => 1,fun _ => contDiff_const,fun _ _ _ _ => rfl⟩
  simpa [Plane.Cover.pairing,Plane.Cover.integral,f,Plane.dot,dir] using K.green f g

theorem integrable_field (K : Plane.Cover ι) (g : Plane.Field K) (i : ι) :
    Integrable (fun z => K.weight i i z * hessian Radial.J (g.val i) 1 Complex.I z) := by
  have h : ContDiff ℝ ∞ (hessian Radial.J (g.val i) 1 Complex.I) :=
    contDiff_const.mul ((smooth_dir (smooth_dir (g.smooth i) _) _).sub
      (smooth_dir (smooth_dir (g.smooth i) _) _))
  exact Continuous.integrable_of_hasCompactSupport ((K.smooth i i).mul h).continuous
    ((K.compact i).mul_right (f' := hessian Radial.J (g.val i) 1 Complex.I))

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
