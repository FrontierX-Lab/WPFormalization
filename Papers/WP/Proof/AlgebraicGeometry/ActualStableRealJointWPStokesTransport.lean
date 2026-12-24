import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusAway

/-! Transport the partition terms for forms defined off a null set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

variable {ι : Type} [Fintype ι] (C : Cover ι) (a : ι → Ω)

def leftPart (i j : ι) (z : ℂ) :=
  C.weight i j z * exterior (C.weight i i) (a i) z

def rightPart (i j : ι) (z : ℂ) :=
  C.weight i i z * exterior (C.weight i j) (a i) z

theorem transport_form (i j : ι)
    (he : ∀ᵐ z : ℂ, z ∈ (C.change i j).source →
      a i z = (a j (C.change i j z)).comp (fderiv ℝ (C.change i j) z)) :
    (∫ z, leftPart C a i j z) = ∫ z, rightPart C a j i z := by
  let T := C.change i j
  have hl : ∀ z ∉ T.source, leftPart C a i j z = 0 := by
    intro z hz
    by_cases hi : z ∈ tsupport (C.weight i i)
    · have he : z ∉ tsupport (C.weight i j) := fun h => hz (C.left i j ⟨hi,h⟩)
      have hv : C.weight i j z = 0 := (notMem_tsupport_iff_eventuallyEq.mp he).self_of_nhds
      simp only [leftPart, hv, zero_mul]
    · simp only [leftPart, exterior_zero hi, mul_zero]
  have hr : ∀ z ∉ T.target, rightPart C a j i z = 0 := by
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
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem T.open_source.measurableSet, ae_restrict_of_ae he] with z hz h
  have h₁ : C.weight i i =ᶠ[𝓝 z] C.weight j i ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw using (C.move _ _ w hw).2
  change leftPart C a i j z = |(fderiv ℝ T z).det| • rightPart C a j i (T z)
  rw [leftPart,rightPart,(C.move i j z hz).1,exterior_change (C.holomorphic i j z hz)
    ((C.smooth j i).differentiable (by simp) _) h₁ (h hz),smul_eq_mul]
  unfold T
  ring

theorem leftPart_sum (i : ι) (z : ℂ) :
    ∑ j, leftPart C a i j z = exterior (C.weight i i) (a i) z := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he := (C.unity i z hz).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at he
    rw [show ∑ j, leftPart C a i j z =
        (∑ j, C.weight i j z) * exterior (C.weight i i) (a i) z by
      simp only [Finset.sum_mul, leftPart], he, one_mul]
  · simp [leftPart, exterior_zero hz]

theorem rightPart_sum (i : ι) (z : ℂ) : ∑ j, rightPart C a i j z = 0 := by
  by_cases hz : z ∈ tsupport (C.weight i i)
  · have he (v : ℂ) : ∑ j, dir v (C.weight i j) z = 0 := by
      have hu := (C.unity i z hz).fderiv_eq (𝕜 := ℝ)
      rw [fderiv_sum (fun j _ => (C.smooth i j).differentiable (by simp) z)] at hu
      simpa [dir] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hu
    simp only [rightPart, ← Finset.mul_sum, exterior, Finset.sum_sub_distrib,
      ← Finset.sum_mul, he, zero_mul, sub_zero, mul_zero]
  · have he : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp [rightPart, he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
