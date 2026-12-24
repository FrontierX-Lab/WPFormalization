import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchAnti
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreConformalEnergy

/-! The weighted first derivative of a primitive is a density on fibre overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

open ComplexEtale.Pieces.Moving.FibreIntegral

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

def spinBorder (f : ℂ → ℝ) (P : ℂ → ℂ) (z : ℂ) := (dz Δ (asComplex f) z * P z).im

theorem spin_border_zero {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) (P : ℂ → ℂ) :
    spinBorder f P z = 0 := by
  have he : asComplex f =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simp [asComplex,hw]
  simp [spinBorder,dz,rd,he.fderiv_eq (𝕜 := ℝ)]

theorem spin_border_change {f g : ℂ → ℝ} {p q F : ℂ → ℂ} {z : ℂ}
    (hg : ContDiff ℝ ∞ g) (ha : DifferentiableAt ℂ F z)
    (he : f =ᶠ[𝓝 z] g ∘ F) (hp : p z = q (F z) * deriv F z) :
    spinBorder f p z = |(fderiv ℝ F z).det| * spinBorder g q (F z) := by
  have h : asComplex f =ᶠ[𝓝 z] asComplex g ∘ F := he.fun_comp Complex.ofReal
  have hd := (asComplex_smooth hg.contDiffAt : SmoothAt (asComplex g) (F z)).differentiableAt
    (by simp)
  rw [spinBorder,spinBorder,dz_congr h Δ,spin_anti_comp ha hd,hp,
    ha.fderiv_restrictScalars ℝ,Plane.determinant]
  have ha' : fderiv ℂ F z 1 = deriv F z := rfl
  rw [ha',show conj (deriv F z) * dz Δ (asComplex g) (F z) * (q (F z) * deriv F z) =
    deriv F z * conj (deriv F z) * (dz Δ (asComplex g) (F z) * q (F z)) by ring,
    Complex.mul_conj,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

variable {ι : Type} [Fintype ι] (C : Plane.Cover ι) (P : ι → ℂ → ℂ)

def spinSource (a b : ι) (z : ℂ) := spinBorder (C.weight a a) (P a) z * C.weight a b z

def spinTarget (a b : ι) (z : ℂ) := spinBorder (C.weight a b) (P a) z * C.weight a a z

theorem spin_weight_sum (a : ι) (z : ℂ) :
    (∑ b, spinSource C P a b z) = spinBorder (C.weight a a) (P a) z ∧
      (∑ b, spinTarget C P a b z) = 0 := by
  by_cases hz : z ∈ tsupport (C.weight a a)
  · have hu := (C.unity a z hz).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at hu
    have he (v : ℂ) : ∑ b, dir v (C.weight a b) z = 0 := by
      have h := (C.unity a z hz).fderiv_eq (𝕜 := ℝ)
      rw [fderiv_sum (fun b _ => (C.smooth a b).differentiable (by simp) z)] at h
      simpa [dir] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
    have hr (b : ι) (v : ℂ) : rd v (asComplex (C.weight a b)) z = dir v (C.weight a b) z :=
      rd_real (C.smooth a b).contDiffAt v
    have hd : (∑ b, dz Δ (asComplex (C.weight a b)) z) = 0 := by
      simp only [dz,hr,Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Complex.ofReal_sum,he,mul_zero,Complex.ofReal_zero,sub_zero]
    simp only [spinSource,spinTarget,← Finset.mul_sum,hu,mul_one,← Finset.sum_mul,
      spinBorder,← Complex.im_sum,hd,zero_mul,Complex.zero_im,and_self]
  have he : C.weight a a z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
  simp [spinSource,spinTarget,he,spin_border_zero hz]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
