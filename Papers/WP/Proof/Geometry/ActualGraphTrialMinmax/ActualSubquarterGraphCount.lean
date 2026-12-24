import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualGraphMinmaxCount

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

/-- Original finite-area, noncompact specialization below one quarter. Actual
self-adjointness, nonnegativity and the essential threshold are consumed from
the existing complete-quotient classical sources, not supplied as new fields. -/
theorem actual_physical_subquarter_graph_count
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hnoncompact : ¬ IsCompact (univ : Set (ActualPDE.Surface Gamma)))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (V : Submodule ℂ (Components Gamma F → ℂ)) [FiniteDimensional ℂ V]
    (hconst : (fun _ => (1 : ℂ)) ∈ V) (t : ℝ) (ht : 0 < t) (htgap : t < 1 / 4) :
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
  have hspec := ActualOperator.finite_area_noncompact_spectrum Gamma hG hnoncompact
  have hess : PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian Gamma hG) ∩
      Iio (1 / 4 : ℝ) = ∅ := by
    rw [hspec.2.1, Ici_inter_Iio, Ico_self]
  exact actual_physical_graph_point_count Gamma F hs hd hG
    (ActualOperator.laplacian_selfAdjoint Gamma hG)
    (ActualOperator.laplacian_nonnegative Gamma hG) (1 / 4) (by norm_num) hess
    hf b hb0 hb hsmall V hconst t ht htgap hV

end WP.V5.Stage1.FermiCollar
