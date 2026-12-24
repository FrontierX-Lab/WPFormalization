import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalProjection
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)

/-- The canonical ambient projection onto the closure of the actual window.
For a finite-dimensional window, this is the projection onto the window itself. -/
def actualClosedWindowProjection : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ :=
  (actualWindowSpace Γ hG t).topologicalClosure.starProjection

section FiniteWindow
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

/-- The real Mathlib orthogonal projection onto the SAME literal actual
window, with its codomain retained. Finiteness is a normal proof parameter,
not a chosen projection or a statistical field. -/
def actualWindowProjectionOnto : ActualPDE.L2Space Γ →L[ℂ] (actualWindowSpace Γ hG t) :=
  (actualWindowSpace Γ hG t).orthogonalProjectionOnto

/-- The same actual orthogonal projection as an operator on the actual L2. -/
def actualWindowProjection : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ :=
  (actualWindowSpace Γ hG t).starProjection

theorem actualClosedWindowProjection_eq :
    actualClosedWindowProjection Γ hG t = actualWindowProjection Γ hG t := by
  apply ContinuousLinearMap.ext
  intro v
  unfold actualClosedWindowProjection actualWindowProjection
  apply (actualWindowSpace Γ hG t).topologicalClosure.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.topologicalClosure_eq_self]
    exact (actualWindowSpace Γ hG t).starProjection_apply_mem v
  · rw [Submodule.topologicalClosure_eq_self]
    exact (actualWindowSpace Γ hG t).sub_starProjection_mem_orthogonal v

theorem projection_subtype_comp :
    (actualWindowSpace Γ hG t).subtypeL.comp (actualWindowProjectionOnto Γ hG t) = actualWindowProjection Γ hG t := rfl

theorem projection_mem_window (v : ActualPDE.L2Space Γ) :
    actualWindowProjection Γ hG t v ∈ (actualWindowSpace Γ hG t) := (actualWindowSpace Γ hG t).starProjection_apply_mem v

theorem projection_eq_self (v : ActualPDE.L2Space Γ) (hv : v ∈ (actualWindowSpace Γ hG t)) :
    actualWindowProjection Γ hG t v = v := (actualWindowSpace Γ hG t).starProjection_eq_self_iff.mpr hv

theorem projection_complement_mem (v : ActualPDE.L2Space Γ) :
    v - actualWindowProjection Γ hG t v ∈ (actualWindowSpace Γ hG t)ᗮ := (actualWindowSpace Γ hG t).sub_starProjection_mem_orthogonal v

theorem projection_norm_le_one : ‖actualWindowProjection Γ hG t‖ ≤ 1 :=
  (actualWindowSpace Γ hG t).starProjection_norm_le

theorem projection_apply_norm_le (v : ActualPDE.L2Space Γ) :
    ‖actualWindowProjection Γ hG t v‖ ≤ ‖v‖ := (actualWindowSpace Γ hG t).norm_starProjection_apply_le v

theorem projection_complement_eq :
    ContinuousLinearMap.id ℂ (ActualPDE.L2Space Γ) - actualWindowProjection Γ hG t =
      (actualWindowSpace Γ hG t)ᗮ.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  exact ((actualWindowSpace Γ hG t).starProjection_orthogonal_val v).symm

theorem projection_complement_norm_le_one :
    ‖ContinuousLinearMap.id ℂ (ActualPDE.L2Space Γ) - actualWindowProjection Γ hG t‖ ≤ 1 := by
  rw [projection_complement_eq Γ hG t]
  exact (actualWindowSpace Γ hG t)ᗮ.starProjection_norm_le

theorem projection_idempotent :
    (actualWindowProjection Γ hG t).comp (actualWindowProjection Γ hG t) =
      actualWindowProjection Γ hG t := by
  apply ContinuousLinearMap.ext
  intro v
  exact projection_eq_self Γ hG t _ (projection_mem_window Γ hG t v)

end FiniteWindow

/-- Finite area supplies the actual projection. The theorem's TYPE contains
no chosen classical-proof-dependent object; the actual projection is built
inside its proof from the already proved window finiteness. -/
theorem actualWindowProjection_exists [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    ∃ P : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ,
      (∀ v, P v ∈ (actualWindowSpace Γ hG t)) ∧ (∀ v ∈ (actualWindowSpace Γ hG t), P v = v) ∧
      (∀ v, v-P v ∈ (actualWindowSpace Γ hG t)ᗮ) ∧ ‖P‖ ≤ 1 ∧ P.comp P=P := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := actualWindowSpace_finite Γ hG t
  exact ⟨actualWindowProjection Γ hG t,projection_mem_window Γ hG t,
    projection_eq_self Γ hG t,projection_complement_mem Γ hG t,
    projection_norm_le_one Γ hG t,projection_idempotent Γ hG t⟩

end WP.V5.Stage1.CriticalProjection
