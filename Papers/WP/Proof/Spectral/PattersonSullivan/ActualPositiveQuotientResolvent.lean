import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative
import Papers.WP.Proof.Spectral.PattersonSullivan.SpectralLower
import Papers.WP.Proof.Spectral.PattersonSullivan.ActualResolventPositivity
import Papers.WP.Proof.Spectral.PattersonSullivan.PattersonSullivanSpectralUpper

/-! The nonnegative solution of the actual quotient resolvent equation,
in its original square-integrable class and original differential graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel WP.V5.Spectral.OperatorFormCore
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving PartialSpectral ActualOperator

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- A real parameter below the original spectral bottom has a nonnegative
smooth resolvent solution for every nonnegative compact smooth source. -/
theorem actual_positiveQuotientResolventSolvable
    (hG : GraphSingleValued (closedDifferentialGraph G)) (lam : ℝ)
    (hlam : lam < sInf (realSpectrum (laplacian G hG))) :
    PositiveQuotientResolventSolvable G lam := by
  intro F hFcont hFcomp hFnonneg hFlift
  let source (q : ActualPDE.Surface G) : ℂ := (F q : ℂ)
  have hc : Continuous source := Complex.continuous_ofReal.comp hFcont
  have hS : ActualPDE.IsSmoothSquareIntegrable G source :=
    ⟨hFlift, hc.memLp_of_hasCompactSupport (hFcomp.comp_left Complex.ofReal_zero)⟩
  let : Nontrivial (ActualOperator.H G) := actual_quotient_L2_nontrivial G
  let A := laplacian G hG
  let f := hS.2.toLp source
  have hSelf := laplacian_selfAdjoint G hG
  have hLeast := nonnegative_realSpectrum_isLeast A hSelf (laplacian_isClosed G hG)
    (laplacian_nonnegative G hG)
  have hNo : lam ∉ realSpectrum A := fun h => (not_le_of_gt hlam) (hLeast.2 h)
  have hRes : IsResolventAt A (lam : ℂ) := by
    have hNot : ¬ ¬ IsResolventAt A (lam : ℂ) := hNo
    exact not_not.mp hNot
  obtain ⟨R, hRight, _⟩ := hRes
  obtain ⟨hDom, hEq⟩ := hRight f
  let U : A.domain := ⟨R f, hDom⟩
  have hEq' : A U = (lam : ℂ) • (U : ActualOperator.H G) + f := by
    have h := eq_add_of_sub_eq hEq
    exact h.trans (add_comm _ _)
  have hFae : ∀ᵐ q ∂OrbitSurface.area G, (f q).im = 0 ∧ 0 ≤ (f q).re := by
    filter_upwards [hS.2.coeFn_toLp] with q hq
    simpa only [f, hq, source, Complex.ofReal_im, Complex.ofReal_re, true_and] using hFnonneg q
  have hUae := actual_resolvent_ae_nonnegative G hG lam hlam f hFae U hEq
  have hPair : ((U : ActualOperator.H G), (lam : ℂ) • (U : ActualOperator.H G) + f) ∈
      A.graph := by
    rw [← hEq']
    exact A.mem_graph U
  have hAdj : ((U : ActualOperator.H G), (lam : ℂ) • (U : ActualOperator.H G) + f) ∈
      A.graph.adjoint := by
    rw [← A.adjoint_graph_eq_graph_adjoint hSelf.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hSelf]
    exact hPair
  have hCore : ((U : ActualOperator.H G), (lam : ℂ) • (U : ActualOperator.H G) + f) ∈
      (compactCoreGraph G).adjoint := by
    exact (Submodule.mem_adjoint_iff _ _).mpr
      (fun x y hxy => (Submodule.mem_adjoint_iff _ _).mp hAdj x y
        (compactGraph_le_laplacian_graph G hG hxy))
  obtain ⟨u, hu, hPDE, hAe⟩ := actual_adjoint_forced_vector_has_smooth_section G
    (U : ActualOperator.H G) lam source hS hc.measurable hCore
  have hUcont := actual_complex_surface_continuous G u (hu.1.of_le (by simp))
  have hRealAe : ∀ᵐ q ∂ActualPDE.surfaceArea G, (u q).im = 0 ∧ 0 ≤ (u q).re := by
    filter_upwards [hAe, hUae] with q hq hPos
    rwa [hq]
  have hImag : (fun q => (u q).im) = 0 :=
    Measure.eq_of_ae_eq (hRealAe.mono fun _ h => h.1)
      (Complex.continuous_im.comp hUcont) continuous_const
  let Y (q : ActualPDE.Surface G) : ℝ := (u q).re
  have hYCont : Continuous Y := Complex.continuous_re.comp hUcont
  have hNonneg : (fun q => max 0 (Y q)) = Y :=
    Measure.eq_of_ae_eq (hRealAe.mono fun _ h => max_eq_right h.2)
      (continuous_const.max hYCont) hYCont
  have hY (q : ActualPDE.Surface G) : 0 ≤ Y q :=
    le_max_left _ _ |>.trans_eq (congrFun hNonneg q)
  have huReal : (fun q => (Y q : ℂ)) = u := by
    funext q
    apply Complex.ext
    · simp [Y]
    · simpa only [Complex.ofReal_im, Pi.zero_apply] using (congrFun hImag q).symm
  refine ⟨Y, hY, ?_, ?_⟩
  · rw [huReal]
    exact hu.1.of_le (by simp)
  · intro z
    have he := hPDE z
    rw [← huReal] at he
    simpa only [source, Complex.ofReal_add, Complex.ofReal_mul] using he

#print axioms actual_positiveQuotientResolventSolvable

end WP.V5.Spectral.PattersonSullivan
