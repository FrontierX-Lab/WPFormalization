import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnergyPartition

/-! Cancellation of the terms in which the derivative falls on a cutoff.
All changes of variables and finite integration steps use the actual Lebesgue measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

theorem smooth_dot {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dot f g) :=
  ((smooth_dir hf _).mul (smooth_dir hg _)).add
    ((smooth_dir hf _).mul (smooth_dir hg _))

theorem compact_dot {f : ℂ → ℝ} (h : HasCompactSupport f) (g : ℂ → ℝ) :
    HasCompactSupport (dot f g) :=
  ((h.fderiv_apply ℝ 1).mul_right (f' := dir 1 g)).add
    ((h.fderiv_apply ℝ Complex.I).mul_right (f' := dir Complex.I g))

namespace Cover

variable {ι : Type} [Fintype ι] (C : Cover ι) (f g : Field C)

theorem fromDisk_int (i j : ι) : Integrable (C.fromDisk f g i j) := by
  have h : Continuous (C.fromDisk f g i j) :=
    (((C.smooth i j).mul (f.smooth i)).mul
      (smooth_dot (C.smooth i i) (g.smooth i))).continuous
  exact h.integrable_of_hasCompactSupport
    ((compact_dot (C.compact i) (g.val i)).mul_left (f := C.weight i j * f.val i))

theorem toDisk_int (i j : ι) : Integrable (C.toDisk f g i j) := by
  have h : Continuous (C.toDisk f g i j) :=
    (((C.smooth i i).mul (f.smooth i)).mul
      (smooth_dot (C.smooth i j) (g.smooth i))).continuous
  exact h.integrable_of_hasCompactSupport
    (((C.compact i).mul_right (f' := f.val i)).mul_right (f' := dot (C.weight i j) (g.val i)))

theorem fromDisk_sum (i : ι) (z : ℂ) :
    ∑ j, C.fromDisk f g i j z = f.val i z * dot (C.weight i i) (g.val i) z := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he := (C.unity i z hz).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at he
    rw [show ∑ j, C.fromDisk f g i j z =
        (∑ j, C.weight i j z) * f.val i z * dot (C.weight i i) (g.val i) z by
      simp only [Finset.sum_mul, fromDisk], he, one_mul]
  · simp [fromDisk, dot_zero hz]

theorem toDisk_sum (i : ι) (z : ℂ) : ∑ j, C.toDisk f g i j z = 0 := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he (v : ℂ) : ∑ j, dir v (C.weight i j) z = 0 := by
      have hu := (C.unity i z hz).fderiv_eq (𝕜 := ℝ)
      rw [fderiv_sum (fun j _ => (C.smooth i j).differentiable (by simp) z)] at hu
      simpa [dir] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hu
    simp only [toDisk, ← Finset.mul_sum, dot, Finset.sum_add_distrib,
      ← Finset.sum_mul, he, zero_mul, add_zero, mul_zero]
  · have he : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp [toDisk, he]

theorem cancel : (∑ i, ∫ z, f.val i z * dot (C.weight i i) (g.val i) z) = 0 := by
  calc
    _ = ∑ i, ∑ j, ∫ z, C.fromDisk f g i j z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.fromDisk_int f g i j)]
      simp only [fromDisk_sum]
    _ = ∑ i, ∑ j, ∫ z, C.toDisk f g i j z := by
      simp only [transport]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.toDisk_int f g i j)]
      simp only [toDisk_sum, integral_zero]

end Cover

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
