import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Papers.WP.Proof.Spectral.ActualCuspWeyl.Noncompact
import Papers.WP.Proof.Spectral.ActualCuspWeyl.LogProfileLp
import Papers.WP.Proof.Spectral.ActualCuspWeyl.ProfileBounds
import Papers.WP.Proof.Spectral.OperatorFormCore.NormalizedWeylPackets
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! The ray starting at one quarter in the essential spectrum of the original
finite-area noncompact quotient, using packets in an actual unit cusp. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Analysis WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.OperatorFormCore PartialSpectral

private theorem exists_norm_bound_of_continuous_compactSupport (f : ℝ → ℂ)
    (hf : Continuous f) (hK : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport f
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [notMem_support.mp (fun hs => ht (subset_closure hs)), norm_zero]
    exact le_max_right _ _

private theorem cuspWeylResidual_eq_logLaplacian_sub
    (χ : ℝ → ℂ) (value k c L : ℝ) (hk : k ^ 2 = value - 1 / 4) :
    (fun t => logCuspProfileLaplacian (cuspWeylProfile χ k c L) t -
      (value : ℂ) • cuspWeylProfile χ k c L t) = cuspWeylResidual χ k c L := by
  funext t
  let x := cuspWeylProfile χ k c L t
  let y := iteratedDeriv 2 (cuspWeylProfile χ k c L) t
  change (1 / 4 : ℝ) • x - y - (value : ℂ) • x = -y - (k ^ 2 : ℝ) • x
  rw [hk, Complex.real_smul, Complex.real_smul, Complex.ofReal_sub]
  simp only [smul_eq_mul]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Every real energy at or above the cusp threshold belongs to the literal
essential spectrum of the original closed differential operator. -/
theorem quarter_ray_subset_actual_essentialRealSpectrum
    (hGraph : GraphSingleValued (closedDifferentialGraph Γ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ))) :
    Ici (1 / 4 : ℝ) ⊆ essentialRealSpectrum (laplacian Γ hGraph) := by
  intro value hValue
  let A := laplacian Γ hGraph
  have hFinite : OrbitSurface.area Γ univ ≠ ⊤ :=
    (measure_lt_top (ActualPDE.surfaceArea Γ) univ).ne
  obtain ⟨p⟩ := exists_primitiveParabolic_of_actual_finite_area_noncompact Γ hFinite hnc
  obtain ⟨γ, P, _, hFrame⟩ := exists_unit_cusp_class_frame Γ (Quotient.mk (parabolicCuspSetoid Γ) p)
  let k := Real.sqrt (value - 1 / 4)
  have hk : k ^ 2 = value - 1 / 4 := Real.sq_sqrt (sub_nonneg.mpr hValue)
  obtain ⟨χ, hχ, hK, hSupp, hB₀, hBfin⟩ := exists_cuspWeylEnvelope
  let B := (∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2)).toReal
  have hB : 0 < B := ENNReal.toReal_pos hB₀.ne' hBfin
  have hBMeasure : ENNReal.ofReal B = ∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2) :=
    ENNReal.ofReal_toReal hBfin
  have hd₁ : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hd₂ : Continuous (iteratedDeriv 2 χ) := hχ.continuous_iteratedDeriv 2 (by simp)
  have hK₁ : HasCompactSupport (deriv χ) :=
    hK.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  have hK₂ : HasCompactSupport (iteratedDeriv 2 χ) := by
    rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
    exact hK₁.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  obtain ⟨M₁, hM₁, hBound₁⟩ := exists_norm_bound_of_continuous_compactSupport _ hd₁ hK₁
  obtain ⟨M₂, hM₂, hBound₂⟩ := exists_norm_bound_of_continuous_compactSupport _ hd₂ hK₂
  let C := 2 * (M₂ + 2 * |k| * M₁) ^ 2
  obtain ⟨c, L, hL, hInf, hDisj⟩ := exists_disjoint_logProfile_windows
  let f (n : ℕ) := cuspWeylProfile χ k (c n) (L n)
  have hF (n : ℕ) : ContDiff ℝ ∞ (f n) := contDiff_cuspWeylProfile χ hχ k (c n) (L n)
  have hFWindow (n : ℕ) : tsupport (f n) ⊆ Icc (c n - L n) (c n + L n) :=
    tsupport_cuspWeylProfile_subset χ hSupp k (c n) (L n) (hL n).1
  have hFComp (n : ℕ) : HasCompactSupport (f n) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hFWindow n)
  have hFPos (n : ℕ) : tsupport (f n) ⊆ Ioi 0 :=
    fun _ ht => (hL n).2.trans_le (hFWindow n ht).1
  have hPair (n : ℕ) := exists_actualUnitCuspLogProfile_in_laplacian Γ P γ.val γ.property
    hFrame hGraph (f n) (hF n) (hFComp n) (hFPos n)
  choose u hu hv hU hV using hPair
  refine mem_essentialRealSpectrum_of_orthogonal_packets A (laplacian_selfAdjoint Γ hGraph)
    (laplacian_isClosed Γ hGraph) (laplacian_nonnegative Γ hGraph) value u L B C
    (fun n => (hL n).1) hInf hB ?_ ?_ ?_
  · intro n
    have hExact := actualUnitCuspLogProfile_lp_norm_sq Γ P γ.val γ.property hFrame
      (f n) (hF n).continuous.measurable (hFPos n) (hu n)
    rw [lintegral_norm_sq_cuspWeylProfile χ hχ.continuous.measurable k (c n) (L n) (hL n).1,
      ← hBMeasure, ← ENNReal.ofReal_mul (hL n).1.le, ← hU n] at hExact
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_pos (hL n).1 hB).le).mp hExact
  · intro n m hnm
    rw [hU n, hU m]
    apply inner_toLp_actualUnitCuspLogProfiles_eq_zero Γ P γ.val γ.property hFrame
    exact (hDisj hnm).mono ((subset_closure).trans (hFWindow n))
      ((subset_closure).trans (hFWindow m))
  · filter_upwards [hInf.eventually_ge_atTop 1] with n hLarge
    let r := cuspWeylResidual χ k (c n) (L n)
    have hRfun : (fun t => logCuspProfileLaplacian (f n) t - (value : ℂ) • f n t) = r :=
      cuspWeylResidual_eq_logLaplacian_sub χ value k (c n) (L n) hk
    have hPairR := actualUnitCuspLogProfile_toLp_sub_smul Γ P γ.val γ.property hFrame
      (value : ℂ) (hu n) (hv n)
    rw [hRfun] at hPairR
    obtain ⟨hm, hE⟩ := hPairR
    have hMeas : Measurable r := by
      rw [← hRfun]
      have hLap : Continuous (logCuspProfileLaplacian (f n)) :=
        ((hF n).continuous.const_smul (1 / 4 : ℝ)).sub
          ((hF n).continuous_iteratedDeriv 2 (by simp))
      exact (hLap.sub ((hF n).continuous.const_smul (value : ℂ))).measurable
    have hRPos : tsupport r ⊆ Ioi 0 := by
      have hW := support_cuspWeylResidual_subset χ hSupp k (c n) (L n) (hL n).1
      exact (closure_minimal hW isClosed_Icc).trans fun _ ht => (hL n).2.trans_le ht.1
    have hExact := actualUnitCuspLogProfile_lp_norm_sq Γ P γ.val γ.property hFrame r hMeas hRPos hm
    have hUpper := lintegral_norm_sq_cuspWeylResidual_le χ (hχ.of_le (by simp))
      hSupp k (c n) (L n) M₁ M₂ hLarge hM₁ hM₂ hBound₁ hBound₂
    rw [hE, ← hU n, ← hV n] at hExact
    change ‖laplacian Γ hGraph (u n) - (value : ℂ) • (u n : H Γ)‖ ^ 2 ≤ C / L n
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp only [C]; positivity)).mp
      (hExact.le.trans hUpper)

end WP.V5.Task2.CriticalMoving.ActualOperator
