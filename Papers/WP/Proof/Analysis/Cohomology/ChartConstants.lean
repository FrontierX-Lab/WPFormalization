import Papers.WP.Proof.Analysis.Cohomology.PlanePrimitive
import Papers.WP.Proof.Analysis.Cohomology.TotalForms
import Mathlib.Analysis.Normed.Module.Connected

/-! Exact scalar derivatives and constants in the original projective charts. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectivePoincare
open SmoothForms ProjectiveDeRham ProjectiveWedge ProjectiveNodal Set
open scoped ContDiff

 theorem primitive_fderiv (f : smoothForms ℂ ℂ 0) (a : smoothForms ℂ ℂ 1)
    (h : differential ℂ ℂ 0 f = a) (z : ℂ) :
    fderiv ℝ (scalarCoefficient f) z = linearOne a z := by
  ext v
  have he := congrArg (fun w : smoothForms ℂ ℂ 1 => w.val z (fun _ => v)) h
  rw [differential_zero_apply] at he
  exact he

 theorem plane_zero_constant (f : smoothForms ℂ ℂ 0) (h : differential ℂ ℂ 0 f = 0) :
    ∃ c : ℂ, ∀ z, scalarCoefficient f z = c := by
  have hd : ∀ z, fderiv ℝ (scalarCoefficient f) z = 0 := fun z => primitive_fderiv f 0 h z
  obtain ⟨c, hc⟩ := isOpen_univ.exists_is_const_of_fderiv_eq_zero
    (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
    ((scalarCoefficient_smooth f).differentiable (by simp)).differentiableOn (fun z _ => hd z)
  exact ⟨c, fun z => hc z (mem_univ z)⟩

 theorem puncturedPlane_connected : IsConnected (({0} : Set ℂ)ᶜ) :=
  isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0

 theorem global_zero_constant (f : atlasForms 0) (h : atlasDifferential 0 f = 0) :
    ∃ c : ℂ, f = constantFunction c := by
  have h0 : differential ℂ ℂ 0 (f.val false) = 0 := congrArg (fun a : atlasForms 1 => a.val false) h
  have h1 : differential ℂ ℂ 0 (f.val true) = 0 := congrArg (fun a : atlasForms 1 => a.val true) h
  obtain ⟨c0, hc0⟩ := plane_zero_constant (f.val false) h0
  obtain ⟨c1, hc1⟩ := plane_zero_constant (f.val true) h1
  have he : c0 = c1 := by
    have ht := congrArg zeroValue (compatible f false true 1 (by simp [lineOverlap]))
    change scalarCoefficient (f.val false) 1 =
      zeroValue (((f.val true).val (lineTransition false true 1)).compContinuousLinearMap
        (fderiv ℝ (lineTransition false true) 1)) at ht
    rw [zeroValue_pullback] at ht
    change scalarCoefficient (f.val false) 1 = scalarCoefficient (f.val true) (lineTransition false true 1) at ht
    rw [hc0, hc1] at ht
    exact ht
  refine ⟨c0, ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  apply zeroForm_ext_value
  cases i
  · exact hc0 z
  · exact (hc1 z).trans he.symm

end WP.Geometry.ProjectivePoincare
