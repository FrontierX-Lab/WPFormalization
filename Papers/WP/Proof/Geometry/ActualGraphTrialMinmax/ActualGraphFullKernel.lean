import Papers.WP.Proof.Geometry.ActualGraphTrialLowSpace.ActualGraphLowRayleigh
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! Existing finite-area zero-eigenspace classification is consumed literally.
This file neither introduces an admission nor infers the full kernel from
one known constant. Its existing ordinary root is recorded separately. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Gamma)]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actual_physical_graph_trial_one_eq (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) :
    actualPhysicalGraphTrialMap Gamma F hs hd hf b hb (fun _ => 1) =
      ActualOperator.oneL2 Gamma := by
  have hc : MemLp (fun _ : ActualPDE.Surface Gamma => (1 : ℂ)) 2
      (ActualPDE.surfaceArea Gamma) := memLp_const _
  apply Lp.ext
  exact (actual_physical_graph_trial_constant_ae Gamma F hs hd hf b hb 1).trans hc.coeFn_toLp.symm

/-- True FULL-kernel identification, using precisely the existing finite-area
classical theorem on the SAME complete closed operator. -/
theorem actual_physical_graph_unit_span_eq_full_kernel
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) :
    (ℂ ∙ actualPhysicalGraphTrialMap Gamma F hs hd hf b hb (fun _ => 1)) =
      (ActualOperator.laplacian Gamma hG).ker := by
  have hz : PartialSpectral.eigenspace (ActualOperator.laplacian Gamma hG) 0 =
      (ActualOperator.laplacian Gamma hG).ker := by
    simp only [PartialSpectral.eigenspace, Complex.ofReal_zero, zero_smul,
      sub_zero, LinearPMap.ker]
  rw [← hz, ActualOperator.zero_eigenspace_eq_constants Gamma hG,
    actual_physical_graph_trial_one_eq Gamma F hs hd hf b hb]
  rfl

end WP.V5.Stage1.FermiCollar
