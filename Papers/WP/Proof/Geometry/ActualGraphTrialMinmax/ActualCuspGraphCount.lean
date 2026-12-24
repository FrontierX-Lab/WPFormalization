import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualSubquarterGraphCount
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel ConvexDomain

/-- A genuine actual cusp class forces noncompactness of the SAME ambient
quotient, using the proved compact-domain no-parabolic displacement theorem.
No inference from noncompactness of an open cusp subset is used. -/
theorem actual_surface_noncompact_of_cusp_class
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (c : WP.Geometry.HyperbolicCusps.ParabolicCuspClass Gamma) :
    ¬ IsCompact (univ : Set (OrbitSurface Gamma)) := by
  intro hcompact
  have hQ : IsCompact (imageDomain Gamma univ) := by
    rwa [imageDomain_univ]
  have hnil := isEmpty_parabolicCuspClass Gamma univ UpperHalfPlane.I
    (univInvariant Gamma) univGeodesicallyConvex (mem_univ _) hQ
  exact hnil.false c

open ClassicalTargets PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Gamma)]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

/-- The genuine actual cusp class supplies noncompactness internally. All
other normal spectral conditions are consumed from their exact old sources.
No desired count, graph comparison or random condition is a supplied field. -/
theorem actual_cusp_physical_graph_point_count
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (cusp : WP.Geometry.HyperbolicCusps.ParabolicCuspClass Gamma)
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
  exact actual_physical_subquarter_graph_count Gamma F hs hd hG
    (actual_surface_noncompact_of_cusp_class Gamma cusp)
    hf b hb0 hb hsmall V hconst t ht htgap hV

end WP.V5.Stage1.FermiCollar
