import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormOperator
import Mathlib.Analysis.Meromorphic.Basic

/-! The residual against any completed test is a scalar meromorphic
function of a meromorphic form-valued response and forcing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "D" => closedCoreFormGraph (univ : Set (ActualPDE.Surface Γ))
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

/-- Riesz vector for the residual of the actual completed form. -/
def originalCompleteFormResidualVector (eigenvalue : ℂ) : D × V →L[ℂ] D :=
  (ContinuousLinearMap.fst ℂ D V) - (eigenvalue+1) •
    (((J).adjoint.comp J).comp (ContinuousLinearMap.fst ℂ D V)) +
    (J).adjoint.comp (ContinuousLinearMap.snd ℂ D V)

@[simp] theorem original_complete_form_residual_vector_apply (eigenvalue : ℂ) (x : D) (F : V) :
    originalCompleteFormResidualVector Γ eigenvalue (x,F) = x-(eigenvalue+1) • (J).adjoint (J x)+(J).adjoint F := by
  simp [originalCompleteFormResidualVector]

/-- Fixed testing on the original complete form gives a continuous linear
residual in the form vector and the original physical forcing. -/
def originalCompleteFormResidual (eigenvalue : ℂ) (y : D) : D × V →L[ℂ] ℂ :=
  ((innerSL ℂ y).comp (ContinuousLinearMap.fst ℂ D V)) -
    (eigenvalue+1) • ((innerSL ℂ (J y)).comp ((J).comp (ContinuousLinearMap.fst ℂ D V))) +
    ((innerSL ℂ (J y)).comp (ContinuousLinearMap.snd ℂ D V))

@[simp] theorem original_complete_form_residual_apply (eigenvalue : ℂ) (y x : D) (F : V) :
    originalCompleteFormResidual Γ eigenvalue y (x,F) =
      ⟪y,x⟫_ℂ-(eigenvalue+1)*⟪J y,J x⟫_ℂ+⟪J y,F⟫_ℂ := by
  simp [originalCompleteFormResidual,innerSL_apply_apply,smul_eq_mul]

theorem original_complete_form_residual_eq_inner (eigenvalue : ℂ) (y x : D) (F : V) :
    originalCompleteFormResidual Γ eigenvalue y (x,F) =
      ⟪y,originalCompleteFormResidualVector Γ eigenvalue (x,F)⟫_ℂ := by
  rw [original_complete_form_residual_apply,original_complete_form_residual_vector_apply,
    inner_add_right,inner_sub_right,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right (J) y (J x),
    ContinuousLinearMap.adjoint_inner_right (J) y F]

/-- Zero residual on every complete test makes the pair the original
differential graph pair. -/
theorem original_graph_of_complete_form_residual_zero
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (eigenvalue : ℂ) (x : D) (F : V)
    (h : ∀ y : D, originalCompleteFormResidual Γ eigenvalue y (x,F)=0) :
    (J x,eigenvalue • J x-F) ∈ (laplacian Γ hG).graph := by
  apply (original_graph_complete_form_representation Γ hG _ _).mpr
  refine ⟨x,rfl,fun y => ?_⟩
  have hY := h y
  rw [original_complete_form_residual_apply] at hY
  rw [inner_sub_right,inner_smul_right]
  rw [add_mul,one_mul] at hY
  linear_combination hY

theorem meromorphicAt_linear_test {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {f : ℂ → E} {s : ℂ} (hf : MeromorphicAt f s) :
    MeromorphicAt (fun z => L (f z)) s := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n,?_⟩
  have h := (L.analyticAt ((s-s)^n • f s)).comp (f := fun z => (z-s)^n • f z) hn
  change AnalyticAt ℂ (fun z => L ((z-s)^n • f z)) s at h
  simpa only [map_smul] using h

theorem original_complete_form_residual_vector_meromorphic
    (Λ : ℂ → ℂ) (hΛ : Meromorphic Λ) (x : ℂ → D) (hx : Meromorphic x)
    (F : ℂ → V) (hF : Meromorphic F) :
    Meromorphic (fun z => originalCompleteFormResidualVector Γ (Λ z) (x z,F z)) := by
  intro z
  simp only [original_complete_form_residual_vector_apply]
  have h₂ := meromorphicAt_linear_test ((J).adjoint.comp J) (hx z)
  have h₃ := meromorphicAt_linear_test (J).adjoint (hF z)
  exact ((hx z).fun_sub (((hΛ z).fun_add (MeromorphicAt.const (1:ℂ) z)).fun_smul h₂)).fun_add h₃

theorem original_complete_form_residual_analyticAt
    (Λ : ℂ → ℂ) (x : ℂ → D) (F : ℂ → V) (y : D) (z : ℂ)
    (hΛ : AnalyticAt ℂ Λ z) (hx : AnalyticAt ℂ x z) (hF : AnalyticAt ℂ F z) :
    AnalyticAt ℂ (fun s => originalCompleteFormResidual Γ (Λ s) y (x s,F s)) z := by
  simp only [original_complete_form_residual_apply]
  have h₁ := ((innerSL ℂ y).analyticAt (x z)).comp hx
  have h₂ := (((innerSL ℂ (J y)).comp J).analyticAt (x z)).comp hx
  have h₃ := ((innerSL ℂ (J y)).analyticAt (F z)).comp hF
  exact (h₁.sub ((hΛ.add analyticAt_const).mul h₂)).add h₃

/-- The actual residual on a fixed full-form test is meromorphic. -/
theorem original_complete_form_residual_meromorphic
    (Λ : ℂ → ℂ) (hΛ : Meromorphic Λ) (x : ℂ → D) (hx : Meromorphic x)
    (F : ℂ → V) (hF : Meromorphic F) (y : D) :
    Meromorphic (fun z => originalCompleteFormResidual Γ (Λ z) y (x z,F z)) := by
  intro z
  simp only [original_complete_form_residual_apply]
  have h₁ := meromorphicAt_linear_test (innerSL ℂ y) (hx z)
  have h₂ := meromorphicAt_linear_test ((innerSL ℂ (J y)).comp J) (hx z)
  have h₃ := meromorphicAt_linear_test (innerSL ℂ (J y)) (hF z)
  simp only [innerSL_apply_apply,ContinuousLinearMap.comp_apply] at h₁ h₂ h₃
  exact (h₁.fun_sub (((hΛ z).fun_add (MeromorphicAt.const (1:ℂ) z)).fun_mul h₂)).fun_add h₃

#print axioms original_graph_of_complete_form_residual_zero
#print axioms original_complete_form_residual_vector_meromorphic
#print axioms original_complete_form_residual_meromorphic

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
