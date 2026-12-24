import Papers.WP.Proof.Spectral.ActualLaplacian.ActualSelfAdjoint
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeEigenspaceIdentification
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreGreen
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity

/-! Classical realization obligations for the explicitly specified quotient PDE.

The compact-core Green symmetry and positivity are proved on the actual
quotient. The closed graph is self-adjoint, and its eigenspaces agree with the smooth
PDE eigensections on the original quotient.
The free discrete quotient is connected, complete, boundaryless and locally
hyperbolic; completeness already follows from its public ProperSpace instance.

A compact-cutoff estimate excludes the negative eigenvectors of the compact
core adjoint. Local regularity uses the original plane charts and area.
-/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open PartialSpectral WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual compact core defines an operator on L² classes. Smooth
representatives are continuous and the same quotient area has full support. -/
theorem compactCoreGraph_singleValued : GraphSingleValued (compactCoreGraph Γ) := by
  intro p hp hpzero
  obtain ⟨u, v, hu, hv, _, heq, hup, hvp⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ p).mp hp
  have hcont : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have h := hu.1.continuousOn.comp_continuous
      (f := fun z : ℍ => (z : ℂ)) UpperHalfPlane.continuous_coe (fun z => z.im_pos)
    convert h using 1
    funext z
    simp [ActualPDE.zeroExtendedLift, z.im_pos]
  have hzero : u = (0 : ActualPDE.Surface Γ → ℂ) := by
    have hae := hu.2.coeFn_toLp
    rw [hup, hpzero] at hae
    exact Measure.eq_of_ae_eq
      (hae.symm.trans (Lp.coeFn_zero ℂ 2 (ActualPDE.surfaceArea Γ))) hcont continuous_const
  have hvzero : v = 0 := by
    funext x
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [← heq, hzero, WP.V5.Stage1.CriticalTrials.positiveHyperbolicExpression_zero]
    rfl
  rw [← hvp]
  subst v
  exact MemLp.toLp_zero hv

/-- Density of the actual compactly supported smooth domain, including existence
of the descended Laplacian component in the same actual area space. -/
theorem compactCoreGraph_dense :
    Dense ((compactCoreGraph Γ).map (LinearMap.fst ℂ (H Γ) (H Γ)) : Set (H Γ)) :=
  compactCoreGraph_dense_proved Γ

/-- Green's identity on the actual quotient C_c-infinity core. -/
theorem minimalLaplacian_formallySymmetric
    (hG : GraphSingleValued (compactCoreGraph Γ)) :
    (minimalLaplacian Γ hG).IsFormalAdjoint (minimalLaplacian Γ hG) := by
  let T := minimalLaplacian Γ hG
  have hT : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ hG
  intro u v
  have hu := T.mem_graph u
  have hv := T.mem_graph v
  rw [hT] at hu hv
  exact compactCoreGraph_green_symmetry Γ ((u : H Γ), T u) ((v : H Γ), T v) hu hv

/-- Closability of the specified compact-core differential expression. -/
theorem closedDifferentialGraph_singleValued :
    GraphSingleValued (closedDifferentialGraph Γ) := by
  let h0 := compactCoreGraph_singleValued Γ
  let T := minimalLaplacian Γ h0
  have hD : Dense (T.domain : Set (H Γ)) := compactCoreGraph_dense Γ
  have hT : T ≤ T.adjoint := (minimalLaplacian_formallySymmetric Γ h0).le_adjoint hD
  have hClosable := (T.adjoint_isClosed hD).isClosable.leIsClosable hT
  have hgraph : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ h0
  have hclosure : T.closure.graph = closedDifferentialGraph Γ := by
    rw [← hClosable.graph_closure_eq_closure_graph, hgraph]
    rfl
  intro p hp hz
  rw [← hclosure] at hp
  exact T.closure.graph_fst_eq_zero_snd hp hz

/-- The literal closed graph construction is the graph closure of the literal
compact-core operator. The proof uses only Mathlib's general closure uniqueness. -/
theorem laplacian_eq_closure (h0 : GraphSingleValued (compactCoreGraph Γ))
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    laplacian Γ hC = (minimalLaplacian Γ h0).closure := by
  have hc : (minimalLaplacian Γ h0).IsClosable := by
    refine ⟨laplacian Γ hC, ?_⟩
    rw [show (minimalLaplacian Γ h0).graph = compactCoreGraph Γ from
      operatorFromGraph_graph _ h0, laplacian_graph]
    rfl
  apply LinearPMap.eq_of_eq_graph
  rw [laplacian_graph, ← hc.graph_closure_eq_closure_graph]
  rw [show (minimalLaplacian Γ h0).graph = compactCoreGraph Γ from
    operatorFromGraph_graph _ h0]
  rfl

/-- The unique self-adjoint realization on the complete actual quotient.
The proof parameter only certifies that the specified closed graph is an operator. -/
theorem laplacian_selfAdjoint (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    IsSelfAdjoint (laplacian Γ hC) := by
  exact actual_laplacian_selfAdjoint_from_cutoffs Γ hC

/-- On a complete boundaryless quotient the closed and maximal realizations agree. -/
theorem laplacian_eq_maximal (h0 : GraphSingleValued (compactCoreGraph Γ))
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    laplacian Γ hC = maximalLaplacian Γ h0 := by
  let T := minimalLaplacian Γ h0
  let A := laplacian Γ hC
  have hT : Dense (T.domain : Set (H Γ)) := compactCoreGraph_dense Γ
  have hA : IsSelfAdjoint A := laplacian_selfAdjoint Γ hC
  have hGraph : T.graph.topologicalClosure = A.graph := by
    rw [show T.graph = compactCoreGraph Γ from operatorFromGraph_graph _ h0,
      show A.graph = closedDifferentialGraph Γ from laplacian_graph Γ hC]
    rfl
  have hAdj : T.graph.adjoint = A.graph.adjoint := by
    ext p
    simp only [Submodule.mem_adjoint_iff]
    constructor
    · intro hp a b hab
      let F (q : H Γ × H Γ) : ℂ := inner ℂ q.2 p.1 - inner ℂ q.1 p.2
      have hF : Continuous F :=
        (continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const)
      have hsubset : (T.graph : Set (H Γ × H Γ)) ⊆ {q | F q = 0} := by
        rintro ⟨x, y⟩ hxy
        exact hp x y hxy
      have hclosed : IsClosed {q | F q = 0} := isClosed_eq hF continuous_const
      exact closure_minimal hsubset hclosed (show (a, b) ∈ T.graph.topologicalClosure by
        rwa [hGraph])
    · intro hp a b hab
      exact hp a b (by
        rw [← hGraph]
        exact T.graph.le_topologicalClosure hab)
  change A = T.adjoint
  apply LinearPMap.eq_of_eq_graph
  calc
    A.graph = A.adjoint.graph := by rw [LinearPMap.isSelfAdjoint_def.mp hA]
    _ = A.graph.adjoint := A.adjoint_graph_eq_graph_adjoint hA.dense_domain
    _ = T.graph.adjoint := hAdj.symm
    _ = T.adjoint.graph := (T.adjoint_graph_eq_graph_adjoint hT).symm

theorem laplacian_nonnegative (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    ∀ u : (laplacian Γ hC).domain,
      0 ≤ (inner ℂ (u : H Γ) (laplacian Γ hC u)).re := by
  exact actual_laplacian_nonnegative Γ hC

/-- Full smooth elliptic regularity and converse maximal-domain inclusion. This
counts every L2 eigensection, with no cuspidal/residual restriction and no zero deletion. -/
theorem eigenspace_carrier_eq_pde (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (lam : ℝ) :
    (PartialSpectral.eigenspace (laplacian Γ hC) lam : Set (H Γ)) =
      ActualPDE.eigenL2Vectors Γ lam := by
  exact native_eigenspace_eq_of_isSelfAdjoint Γ hC (laplacian_selfAdjoint Γ hC) lam

theorem eigenspace_eq_pde (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (lam : ℝ) :
    PartialSpectral.eigenspace (laplacian Γ hC) lam = ActualPDE.eigenL2Span Γ lam := by
  rw [ActualPDE.eigenL2Span, ← eigenspace_carrier_eq_pde Γ hC lam]
  exact (Submodule.span_eq _).symm

theorem multiplicity_eq_pde (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (lam : ℝ) :
    PartialSpectral.multiplicity (laplacian Γ hC) lam = ActualPDE.multiplicity Γ lam := by
  unfold PartialSpectral.multiplicity PartialSpectral.extendedDimension ActualPDE.multiplicity
  rw [eigenspace_eq_pde Γ hC lam]

theorem lowSpectrum_eq_pde (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    lowSpectrum Γ hC = ActualPDE.positiveSubquarterMeasure Γ := by
  unfold lowSpectrum PartialSpectral.positiveSubquarterMeasure ActualPDE.positiveSubquarterMeasure
  congr 1
  funext lam
  rw [multiplicity_eq_pde Γ hC lam]

end WP.V5.Task2.CriticalMoving.ActualOperator
