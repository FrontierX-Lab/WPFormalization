import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreConformalEnergy

/-! The gradient contribution on a pairwise overlap may be integrated in either
of the two disk coordinates, without a preferred representative. -/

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

/-- The cutoff numbered j, read in disk i, is denoted by weight i j. Only
the diagonal expression has to have compact support as a function on the plane. -/
structure Cover (ι : Type) [Fintype ι] where
  weight : ι → ι → ℂ → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (weight i j)
  compact : ∀ i, HasCompactSupport (weight i i)
  unity : ∀ i z, z ∈ tsupport (weight i i) → (∑ j, weight i j) =ᶠ[𝓝 z] 1
  change : ι → ι → OpenPartialHomeomorph ℂ ℂ
  holomorphic : ∀ i j z, z ∈ (change i j).source → DifferentiableAt ℂ (change i j) z
  left : ∀ i j, tsupport (weight i i) ∩ tsupport (weight i j) ⊆ (change i j).source
  right : ∀ i j, tsupport (weight j j) ∩ tsupport (weight j i) ⊆ (change i j).target
  move : ∀ i j z, z ∈ (change i j).source →
    weight i j z = weight j j (change i j z) ∧ weight i i z = weight j i (change i j z)

structure Field (C : Cover ι) where
  val : ι → ℂ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val i)
  agree : ∀ i j z, z ∈ (C.change i j).source → val i z = val j (C.change i j z)

theorem dot_zero {z : ℂ} {h : ℂ → ℝ} (hh : z ∉ tsupport h) (g : ℂ → ℝ) :
    dot h g z = 0 := by
  rw [dot_congr (notMem_tsupport_iff_eventuallyEq.mp hh) EventuallyEq.rfl]
  simp [dot, dir]

namespace Cover

variable (C : Cover ι) (f g : Field C)

def fromDisk (i j : ι) (z : ℂ) :=
  C.weight i j z * f.val i z * dot (C.weight i i) (g.val i) z

def toDisk (i j : ι) (z : ℂ) :=
  C.weight i i z * f.val i z * dot (C.weight i j) (g.val i) z

theorem transport (i j : ι) :
    (∫ z, C.fromDisk f g i j z) = ∫ z, C.toDisk f g j i z := by
  let T := C.change i j
  have hl : ∀ z ∉ T.source, C.fromDisk f g i j z = 0 := by
    intro z hz
    by_cases hi : z ∈ tsupport (C.weight i i)
    · have he : z ∉ tsupport (C.weight i j) := fun h => hz (C.left i j ⟨hi,h⟩)
      have hv : C.weight i j z = 0 := (notMem_tsupport_iff_eventuallyEq.mp he).self_of_nhds
      simp only [fromDisk, hv, zero_mul]
    · simp only [fromDisk, dot_zero hi, mul_zero]
  have hr : ∀ z ∉ T.target, C.toDisk f g j i z = 0 := by
    intro z hz
    by_cases hj : z ∈ tsupport (C.weight j j)
    · have he : z ∉ tsupport (C.weight j i) := fun h => hz (C.right i j ⟨hj,h⟩)
      simp only [toDisk, dot_zero he, mul_zero]
    · have hv : C.weight j j z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hj).self_of_nhds
      simp only [toDisk, hv, zero_mul]
  have hd (z) (hz : z ∈ T.source) := ((C.holomorphic i j z hz).restrictScalars ℝ).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply setIntegral_congr_fun T.open_source.measurableSet
  intro z hz
  have h₁ : C.weight i i =ᶠ[𝓝 z] C.weight j i ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw using (C.move _ _ w hw).2
  have h₂ : g.val i =ᶠ[𝓝 z] g.val j ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw using g.agree _ _ w hw
  change C.fromDisk f g i j z = |(fderiv ℝ T z).det| • C.toDisk f g j i (T z)
  rw [fromDisk, toDisk, (C.move i j z hz).1, f.agree i j z hz, dot_congr h₁ h₂,
    conformal (C.holomorphic i j z hz) ((C.smooth j i).differentiable (by simp) _)
      ((g.smooth j).differentiable (by simp) _), smul_eq_mul]
  unfold T
  ring

end Cover

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
