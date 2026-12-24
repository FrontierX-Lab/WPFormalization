import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneDifferential

/-! Stokes on a complex curve using a finite smooth partition of unity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


theorem exterior_smooth {f : ℂ → ℝ} {b : ℂ → ℂ →L[ℝ] ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (exterior f b) :=
  ((smooth_dir hf _).mul (hb.clm_apply contDiff_const)).sub
    ((smooth_dir hf _).mul (hb.clm_apply contDiff_const))

theorem exterior_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (b : ℂ → ℂ →L[ℝ] ℝ) :
    HasCompactSupport (exterior f b) :=
  ((hf.fderiv_apply ℝ 1).mul_right (f' := fun z => b z Complex.I)).sub
    ((hf.fderiv_apply ℝ Complex.I).mul_right (f' := fun z => b z 1))

namespace Cover

variable (C : Cover ι) (a : Differential C)

theorem leftPart_int (i j : ι) : Integrable (C.leftPart a i j) :=
  ((C.smooth i j).mul (exterior_smooth (C.smooth i i) (a.smooth i))).continuous
    |>.integrable_of_hasCompactSupport ((exterior_compact (C.compact i) (a.val i)).mul_left
      (f := C.weight i j))

theorem rightPart_int (i j : ι) : Integrable (C.rightPart a i j) :=
  ((C.smooth i i).mul (exterior_smooth (C.smooth i j) (a.smooth i))).continuous
    |>.integrable_of_hasCompactSupport ((C.compact i).mul_right
      (f' := exterior (C.weight i j) (a.val i)))

theorem leftPart_sum (i : ι) (z : ℂ) :
    ∑ j, C.leftPart a i j z = exterior (C.weight i i) (a.val i) z := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he := (C.unity i z hz).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at he
    rw [show ∑ j, C.leftPart a i j z =
        (∑ j, C.weight i j z) * exterior (C.weight i i) (a.val i) z by
      simp only [Finset.sum_mul, leftPart], he, one_mul]
  · simp [leftPart, exterior_zero hz]

theorem rightPart_sum (i : ι) (z : ℂ) : ∑ j, C.rightPart a i j z = 0 := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he (v : ℂ) : ∑ j, dir v (C.weight i j) z = 0 := by
      have hu := (C.unity i z hz).fderiv_eq (𝕜 := ℝ)
      rw [fderiv_sum (fun j _ => (C.smooth i j).differentiable (by simp) z)] at hu
      simpa [dir] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hu
    simp only [rightPart, ← Finset.mul_sum, exterior, Finset.sum_sub_distrib,
      ← Finset.sum_mul, he, zero_mul, sub_zero, mul_zero]
  · have he : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp [rightPart, he]

theorem cancel_form : (∑ i, ∫ z, exterior (C.weight i i) (a.val i) z) = 0 := by
  calc
    _ = ∑ i, ∑ j, ∫ z, C.leftPart a i j z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.leftPart_int a i j)]
      simp only [leftPart_sum]
    _ = ∑ i, ∑ j, ∫ z, C.rightPart a i j z := by
      simp only [transport_form]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.rightPart_int a i j)]
      simp only [rightPart_sum, integral_zero]

end Cover

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
