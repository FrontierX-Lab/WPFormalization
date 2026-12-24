import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCompact

/-! Product charts around a fixed fibre with a partition of unity. Only the
intersections of supports must be contained in the overlap domains. -/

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

structure Cover (ι : Type) [Fintype ι] (J : E →L[ℝ] E) (x : E) where
  weight : ι → ι → E × ℂ → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (weight i j)
  compact : ∀ i, HasCompactSupport (weight i i)
  unity : ∀ i z, (x, z) ∈ tsupport (weight i i) → (∑ j, weight i j) =ᶠ[𝓝 (x, z)] 1
  change : ι → ι → Change J x
  left : ∀ i j z, (x, z) ∈ tsupport (weight i i) → (x, z) ∈ tsupport (weight i j) →
    z ∈ (change i j).coord.source
  right : ∀ i j z, (x, z) ∈ tsupport (weight j j) → (x, z) ∈ tsupport (weight j i) →
    z ∈ (change i j).coord.target
  move : ∀ i j z, z ∈ (change i j).coord.source →
    weight i j (x, z) = weight j j ((change i j).F (x, z)) ∧
      weight i i =ᶠ[𝓝 (x, z)] weight j i ∘ (change i j).F

structure Field (C : Cover ι J x) where
  val : ι → E × ℂ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val i)
  agree : ∀ i j z, z ∈ (C.change i j).coord.source →
    val i =ᶠ[𝓝 (x, z)] val j ∘ (C.change i j).F

structure Curvature (C : Cover ι J x) where
  form : ι → Form (E × ℂ)
  closed : ∀ i, Closed (product J) (coefficients (form i))
  agree : ∀ i j z, z ∈ (C.change i j).coord.source → ∀ r s,
    coefficients (form i) r s (x, z) =
      coefficients (form j) (fderiv ℝ (C.change i j).F (x, z) r)
        (fderiv ℝ (C.change i j).F (x, z) s) ((C.change i j).F (x, z))

namespace Cover

variable (C : Cover ι J x) (f : Field C) (A : Curvature C) (u v : E)

def fromDisk (i j : ι) (z : ℂ) :=
  C.weight i j (x, z) * wedge J (C.weight i i * f.val i) (A.form i) u v (x, z)

def toDisk (i j : ι) (z : ℂ) :=
  C.weight i i (x, z) * wedge J (C.weight i j * f.val i) (A.form i) u v (x, z)

theorem outside (i j : ι) (z : ℂ) (hz : z ∉ (C.change i j).coord.source) :
    C.fromDisk f A u v i j z = 0 := by
  by_cases hi : (x, z) ∈ tsupport (C.weight i i)
  · have hj := notMem_tsupport_iff_eventuallyEq.mp (mt (C.left i j z hi) hz)
    rw [fromDisk, hj.self_of_nhds, Pi.zero_apply, zero_mul]
  · have he : C.weight i i * f.val i =ᶠ[𝓝 (x, z)] 0 :=
      ((notMem_tsupport_iff_eventuallyEq.mp hi).mul EventuallyEq.rfl).trans
        (EventuallyEq.of_eq (zero_mul _))
    rw [fromDisk, vanishes u v he, mul_zero]

theorem outside' (i j : ι) (z : ℂ) (hz : z ∉ (C.change i j).coord.target) :
    C.toDisk f A u v j i z = 0 := by
  by_cases hj : (x, z) ∈ tsupport (C.weight j j)
  · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (C.right i j z hj) hz)
    have he' : C.weight j i * f.val j =ᶠ[𝓝 (x, z)] 0 :=
      (he.mul EventuallyEq.rfl).trans (EventuallyEq.of_eq (zero_mul _))
    rw [toDisk, vanishes u v he', mul_zero]
  · rw [toDisk, (notMem_tsupport_iff_eventuallyEq.mp hj).self_of_nhds, Pi.zero_apply, zero_mul]

end Cover

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
