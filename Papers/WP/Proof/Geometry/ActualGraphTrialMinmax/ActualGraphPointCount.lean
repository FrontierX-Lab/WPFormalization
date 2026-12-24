import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualGraphFiniteKernelLowSpace
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualCompleteFormMinmaxTarget

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Gamma)]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

/-- The actual graph low space reaches the full positive point count, conditional
only on the independently specified mature complete-form minmax proposition.
The operator kernel classification is genuinely consumed, not added as a field. -/
theorem actual_physical_graph_point_count_of_classical_minmax
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hMin : ActualCompleteFormMinmaxTarget Gamma hG)
    (hSA : IsSelfAdjoint (ActualOperator.laplacian Gamma hG))
    (hpos : ∀ v : (ActualOperator.laplacian Gamma hG).domain,
      0 ≤ (inner ℂ (v : ActualPDE.L2Space Gamma) (ActualOperator.laplacian Gamma hG v)).re)
    (tau : ℝ) (htau : 0 < tau)
    (hess : PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian Gamma hG) ∩
      Iio tau = ∅)
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (V : Submodule ℂ (Components Gamma F → ℂ)) [FiniteDimensional ℂ V]
    (hconst : (fun _ => (1 : ℂ)) ∈ V) (t : ℝ) (ht : 0 < t) (htgap : t < tau) :
    let := finite_components Gamma F hf hs hd
    let := Fintype.ofFinite (Components Gamma F)
    (∀ a ∈ V,
      (∑ c : F, conductance (Classes.length Gamma c.val)
        (physicalTrimmingRadius (Classes.length Gamma c) b) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) ≤
        t * ∑ v : Components Gamma F,
          (OrbitSurface.area Gamma
            (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b)).toReal * ‖a v‖ ^ 2) →
    ((Module.finrank ℂ V - 1 : ℕ) : ℝ≥0∞) ≤
      PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Gamma hG) (Ioc 0 t) := by
  classical
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  dsimp only
  intro hV
  obtain ⟨W, hfin, horth, hdim, hRayleigh⟩ :=
    actual_physical_graph_full_kernel_low_rayleigh_space Gamma F hs hd hG hf b hb0 hb
      hsmall V hconst t ht.le hV
  let : FiniteDimensional ℂ W := hfin
  have hd : Module.finrank ℂ V - 1 = Module.finrank ℂ W := by omega
  rw [hd]
  exact hMin hSA hpos tau htau hess W hfin horth t ht htgap hRayleigh

end WP.V5.Stage1.FermiCollar
