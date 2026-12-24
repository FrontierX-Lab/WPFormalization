import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.NodalComplement
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.SmoothEigenspan
import Papers.WP.Proof.Spectral.ActualConjugation.L2

/-! Every nonzero real vector in the original subquarter eigenspan has
a noncyclic component after removal of a closed part of its nodal set. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Stage1.CyclicMetric WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral.OperatorFormCore WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))

/-- The original smooth representative of a nonzero conjugation-fixed
vector in the full small spectral span, including energy zero, has a
noncyclic complement component for each closed subset of its zeros. -/
theorem actual_real_full_small_eigenspan_nodal_complement
    (v : realEigenspan (laplacian Γ hG) (Ico 0 (1 / 4)))
    (hv : v ≠ 0) (hvReal : actualConjugate Γ (v.val : ActualOperator.H Γ) = (v.val : ActualOperator.H Γ))
    (Z : Set (ActualPDE.Surface Γ)) (hZ : IsClosed Z)
    (hZero : ∀ p ∈ Z, actualEigenspanRepresentative Γ hG (Ico 0 (1 / 4)) v p = 0) :
    ∃ x : ℍ, OrbitSurface.projection Γ x ∉ Z ∧
      ∀ a : SL(2, ℝ),
        componentGroup Γ (connectedComponentIn Zᶜ (OrbitSurface.projection Γ x)) x ≠ Subgroup.zpowers a := by
  let A := laplacian Γ hG
  let S : Set ℝ := Ico 0 (1 / 4)
  let u := actualEigenspanRepresentative Γ hG S v
  obtain ⟨g, hu, hg, hU, hGValue, hDiff⟩ := actualEigenspanRepresentative_spec Γ hG S v
  have hCont : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
    ((hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  have hFixed : actualConjugate Γ (hu.2.toLp u) = hu.2.toLp u := by
    rw [hU]
    exact hvReal
  let : (ActualPDE.surfaceArea Γ).IsOpenPosMeasure := actual_surfaceArea_isOpenPosMeasure Γ
  have hEq : (fun p => conj (u p)) = u := by
    apply Measure.eq_of_ae_eq (μ := ActualPDE.surfaceArea Γ) _ (Complex.continuous_conj.comp hCont) hCont
    have hCa := actualConjugate_coe Γ (hu.2.toLp u)
    rw [hFixed] at hCa
    filter_upwards [hCa, hu.2.coeFn_toLp] with p hCp hp
    change (hu.2.toLp u) p = star ((hu.2.toLp u) p) at hCp
    rw [hp] at hCp
    exact hCp.symm
  have huReal (p : ActualPDE.Surface Γ) : (u p).im = 0 := by
    have him := congrArg Complex.im (congrFun hEq p)
    change (conj (u p)).im = (u p).im at him
    rw [Complex.conj_im] at him
    linarith
  have hRay : (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2 := by
    rw [hU, hGValue]
    exact realEigenspan_energy_lt A (laplacian_selfAdjoint Γ hG) S (1 / 4)
      (fun _ hx => hx.2) v.property (fun h => hv (Subtype.ext h))
  exact actual_smooth_graph_nodal_complement_has_noncyclic_component Γ u g hu hg hDiff huReal hRay Z hZ hZero

end WP.V5.Spectral.Classical
