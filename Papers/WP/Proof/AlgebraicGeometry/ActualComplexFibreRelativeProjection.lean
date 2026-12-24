import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSum
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeOverlap

/-! Hessian of a fibre integral with a varying holomorphic atlas. Move the
terms of a second partition through the overlap integrals before summing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}

namespace Cover

variable (C : Cover ι J x) (f : Field C) (A : Curvature C) (u v : E)

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

theorem from_sum (i : ι) (z : ℂ) : ∑ j, C.fromDisk f A u v i j z =
    wedge J (C.weight i i * f.val i) (A.form i) u v (x, z) := by
  by_cases h : (x, z) ∈ tsupport (C.weight i i)
  · have he := (C.unity i z h).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at he
    simp only [fromDisk, ← Finset.sum_mul, he, one_mul]
  · have he : C.weight i i * f.val i =ᶠ[𝓝 (x, z)] 0 :=
      ((notMem_tsupport_iff_eventuallyEq.mp h).mul EventuallyEq.rfl).trans
        (EventuallyEq.of_eq (zero_mul _))
    simp [fromDisk, vanishes u v he]

theorem to_sum (i : ι) (z : ℂ) : ∑ j, C.toDisk f A u v i j z =
    C.weight i i (x, z) * wedge J (f.val i) (A.form i) u v (x, z) := by
  by_cases h : (x, z) ∈ tsupport (C.weight i i)
  · simp only [toDisk, ← Finset.mul_sum, wedge_unity (C.smooth i) (f.smooth i) (C.unity i z h)]
  · simp [toDisk, (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds]

def term (i : ι) := C.weight i i * f.val i * coefficients (A.form i) a b

def value := ∑ i, push (C.term f A i)

theorem term_test (i : ι) : Test (C.term f A i) :=
  ⟨((C.smooth i i).mul (f.smooth i)).mul ((A.closed i).smooth a b),
    ((C.compact i).mul_right (f' := f.val i)).mul_right⟩

theorem project :
    hessian J (C.value f A) u v x =
      ∑ i, ∫ z, C.weight i i (x, z) * wedge J (f.val i) (A.form i) u v (x, z) := by
  calc
    _ = ∑ i, ∑ j, ∫ z, C.fromDisk f A u v i j z := by
      rw [value, hessian_push_sum _ (C.term_test f A)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.fromDisk_int f A u v i j)]
      simp only [from_sum]
      exact push_one u v ⟨(C.smooth i i).mul (f.smooth i), (C.compact i).mul_right⟩
        (A.closed i) x
    _ = ∑ i, ∑ j, ∫ z, C.toDisk f A u v i j z := by
      simp only [transport]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => C.toDisk_int f A u v i j)]
      simp only [to_sum]

end Cover

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
