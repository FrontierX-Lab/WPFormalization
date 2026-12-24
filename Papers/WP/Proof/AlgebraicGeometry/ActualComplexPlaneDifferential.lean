import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneExterior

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

structure Differential (C : Cover ι) where
  val : ι → ℂ → ℂ →L[ℝ] ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val i)
  agree : ∀ i j z, z ∈ (C.change i j).source →
    val i z = (val j (C.change i j z)).comp (fderiv ℝ (C.change i j) z)

namespace Cover

variable (C : Cover ι) (a : Differential C)

def leftPart (i j : ι) (z : ℂ) :=
  C.weight i j z * exterior (C.weight i i) (a.val i) z

def rightPart (i j : ι) (z : ℂ) :=
  C.weight i i z * exterior (C.weight i j) (a.val i) z

theorem transport_form (i j : ι) :
    (∫ z, C.leftPart a i j z) = ∫ z, C.rightPart a j i z := by
  let T := C.change i j
  have hl : ∀ z ∉ T.source, C.leftPart a i j z = 0 := by
    intro z hz
    by_cases hi : z ∈ tsupport (C.weight i i)
    · have he : z ∉ tsupport (C.weight i j) := fun h => hz (C.left i j ⟨hi,h⟩)
      have hv : C.weight i j z = 0 := (notMem_tsupport_iff_eventuallyEq.mp he).self_of_nhds
      simp only [leftPart, hv, zero_mul]
    · simp only [leftPart, exterior_zero hi, mul_zero]
  have hr : ∀ z ∉ T.target, C.rightPart a j i z = 0 := by
    intro z hz
    by_cases hj : z ∈ tsupport (C.weight j j)
    · have he : z ∉ tsupport (C.weight j i) := fun h => hz (C.right i j ⟨hj,h⟩)
      simp only [rightPart, exterior_zero he, mul_zero]
    · have hv : C.weight j j z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hj).self_of_nhds
      simp only [rightPart, hv, zero_mul]
  have hd (z) (hz : z ∈ T.source) := ((C.holomorphic i j z hz).restrictScalars ℝ).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply setIntegral_congr_fun T.open_source.measurableSet
  intro z hz
  have h₁ : C.weight i i =ᶠ[𝓝 z] C.weight j i ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw using (C.move _ _ w hw).2
  change C.leftPart a i j z = |(fderiv ℝ T z).det| • C.rightPart a j i (T z)
  rw [leftPart,rightPart,(C.move i j z hz).1,exterior_change (C.holomorphic i j z hz)
    ((C.smooth j i).differentiable (by simp) _) h₁ (a.agree i j z hz),smul_eq_mul]
  unfold T
  ring

end Cover

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
