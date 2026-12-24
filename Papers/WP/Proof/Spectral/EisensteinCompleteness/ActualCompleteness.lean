import Papers.WP.Proof.Spectral.EisensteinCompleteness.EigenspaceDetector
import Papers.WP.Proof.Spectral.EisensteinCompleteness.InitialCuspOrthogonality
import Papers.WP.Proof.Spectral.EisensteinCompleteness.ResidualSpan
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification
import Papers.WP.Proof.Spectral.EisensteinResidue.ActualResidueLimit

/-! The exact width-one Eisenstein residues span the orthogonal
noncuspidal part of the actual positive subquarter eigenspace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace BigOperators

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.ResidualCompletenessCandidate WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Stage1.RegularizedHeat.EisensteinResidue

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "H" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

theorem original_upper_right_remainder_cusp_orthogonal
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T : ℝ} (hT : C.height j < T) (F : ℂ → H)
    (hF : ∀ s, AnalyticAt ℂ F s ∧ (F s : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j s T)
    (v : H) (hv : v ∈ Cusps.cuspidalSubspace C) (s : ℂ) (hs : 1 / 2 < s.re) (hi : 0 < s.im) :
    ⟪v, -(partialResolvent (laplacian Γ hG) (s * (1 - s)) (F s))⟫_ℂ = 0 := by
  let A := laplacian Γ hG
  let U : Set ℂ := {s | 1 / 2 < s.re} ∩ {s | 0 < s.im}
  let W (z : ℂ) := -(partialResolvent A (z * (1 - z)) (F z))
  let g (z : ℂ) := innerSL ℂ v (W z)
  have hRes (z : ℂ) (hz : z ∈ U) : IsResolventAt A (z * (1 - z)) :=
    actual_eisenstein_eigenvalue_resolvent Γ hG z hz.1 (ne_of_gt hz.2)
  have hg : AnalyticOnNhd ℂ g U := fun z hz =>
    ((innerSL ℂ v).analyticAt (W z)).comp
      (actual_resolvent_remainder_analyticAt Γ hG F z (hF z).1 (hRes z hz))
  have hO : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hC : Convex ℝ U := by
    refine (convex_halfSpace_gt (f := fun z : ℂ => z.re) ?_ _).inter
      (convex_halfSpace_gt (f := fun z : ℂ => z.im) ?_ _)
    · exact ⟨map_add Complex.reCLM, map_smul Complex.reCLM⟩
    · exact ⟨map_add Complex.imCLM, map_smul Complex.imCLM⟩
  let p : ℂ := 2 + Complex.I
  have hp : p ∈ U := by
    change 1 / 2 < p.re ∧ 0 < p.im
    norm_num [p, Complex.add_re, Complex.add_im]
  have hp' : 1 < p.re := by norm_num [p, Complex.add_re]
  have hZ : g =ᶠ[𝓝 p] 0 := by
    filter_upwards [hO.mem_nhds hp, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp'] with z hz hIni
    obtain ⟨hu, huE⟩ := original_initial_eisenstein_smooth_eigenfunction Γ C E hE j z hIni
    have hLp := initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j z hIni hT
    have hEq : hLp.toLp (E j z - originalIncomingCuspWave Γ C j z T) = W z :=
      actual_resolvent_remainder_eq_of_smooth Γ C j hG hT z (hRes z hz) (F z) (hF z).2 (E j z) hu huE hLp
    change ⟪v, W z⟫_ℂ = 0
    rw [← hEq]
    exact original_initial_remainder_cusp_orthogonal Γ C hArea E hE j z hIni hT v hv hLp
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hC.isPreconnected hp hZ ⟨hs, hi⟩

theorem completeness_native : sameActualEisensteinResidualCompleteness := by
  classical
  intro Γ _ _ C hG E hE hArea hFub _hClosure σ hσ hσ₁
  let T := 1 + ∑ j, C.height j
  have hT (j : Fin C.count) : C.height j < T := by
    have h := Finset.single_le_sum (fun i _ => (C.height_pos i).le) (Finset.mem_univ j)
    unfold T
    linarith only [h]
  obtain ⟨P, F, U, hP, hRange, hFix, hForce, hUA, hU0, _hUG, hNear, hLimit⟩ :=
    exists_actual_eisenstein_residue_graph_limit Γ C hG hArea E hE hT σ hσ hσ₁.le
  let V := eigenspace (laplacian Γ hG) (σ * (1 - σ))
  let W (j : Fin C.count) := (U j (σ : ℂ)).1
  let a : ℂ := -(2 * (σ : ℂ) - 1)⁻¹
  have hEqW (j : Fin C.count) : W j = a • P (F j (σ : ℂ)) := hU0 j
  have hσ0 : 0 ≤ σ * (1 - σ) := mul_nonneg (by linarith only [hσ]) (by linarith only [hσ₁])
  have hσq : σ * (1 - σ) < 1 / 4 := by
    nlinarith only [sq_pos_of_ne_zero (show σ - 1 / 2 ≠ 0 from (sub_pos.mpr hσ).ne')]
  rw [Cusps.residualEigenspace, ite_eq_left ⟨hσ0, hσq⟩,
    actualEisensteinResidueSpan_eq_span_range Γ C E σ W hLimit]
  change V ⊓ (Cusps.cuspidalSubspace C)ᗮ = Submodule.span ℂ (range W)
  apply eq_span_range_of_orthogonal_detector
  · intro j
    refine ⟨?_, ?_⟩
    · rw [hEqW]
      exact V.smul_mem a (hRange _)
    · intro v hv
      let γ (t : ℝ) := (σ : ℂ) + (t : ℂ) * Complex.I
      have hγ := upper_imaginary_segment_tendsto σ
      let K := (innerSL ℂ v).comp (ContinuousLinearMap.fst ℂ (ActualOperator.H Γ) (ActualOperator.H Γ))
      have hK : AnalyticAt ℂ (fun z => K (U j z)) (σ : ℂ) :=
        (K.analyticAt (U j (σ : ℂ))).comp (hUA j)
      have hLimK : Tendsto (fun z => K (U j z)) (𝓝[≠] (σ : ℂ)) (𝓝 (K (U j (σ : ℂ)))) :=
        hK.continuousAt.continuousWithinAt
      have hCont : Tendsto (fun t => ⟪v, (U j (γ t)).1⟫_ℂ) (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, W j⟫_ℂ) :=
        hLimK.comp hγ
      have hZero : (fun t => ⟪v, (U j (γ t)).1⟫_ℂ) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
        filter_upwards [hγ.eventually (hNear j), self_mem_nhdsWithin] with t ht ht0
        change 0 < t at ht0
        have htRe : 1 / 2 < (γ t).re := by simpa [γ, Complex.add_re, Complex.mul_re] using hσ
        have htIm : 0 < (γ t).im := by simpa [γ, Complex.add_im, Complex.mul_im] using ht0
        have hRes := actual_eisenstein_eigenvalue_resolvent Γ hG (γ t) htRe (ne_of_gt htIm)
        obtain ⟨hu, huE, hLp⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea
          (γ t) htRe (ne_of_gt htIm) (hT j)
        have hVal := actual_resolvent_remainder_eq_of_smooth Γ C j hG (hT j) (γ t) hRes
          (F j (γ t)) (hForce j (γ t)).2 _ hu huE hLp
        have hUeq : (U j (γ t)).1 = (γ t - (σ : ℂ)) • hLp.toLp
            (E j (γ t) - originalIncomingCuspWave Γ C j (γ t) T) := by
          rw [← MemLp.toLp_const_smul]
          exact Lp.ext ((ht (ne_of_gt htIm)).2.trans ((hLp.const_smul _).coeFn_toLp).symm)
        rw [hUeq, hVal, inner_smul_right, original_upper_right_remainder_cusp_orthogonal Γ C hG
          hArea E hE j (hT j) (F j) (hForce j) v hv (γ t) htRe htIm, mul_zero]
      exact tendsto_nhds_unique hCont (tendsto_const_nhds.congr' hZero.symm)
  · intro v hv hOrth
    have hDen : 2 * (σ : ℂ) - 1 ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.sub_re, Complex.mul_re] at hr
      linarith only [hσ, hr]
    have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hDen)
    have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
    apply actual_cuspidal_of_orthogonal_cusp_forces Γ C hG hFub σ hσ hT
      (fun j => F j (σ : ℂ)) (fun j => (hForce j (σ : ℂ)).2) v hv
    intro j
    have hj := hOrth j
    rw [hEqW, inner_smul_left] at hj
    have hPj := (mul_eq_zero.mp hj).resolve_left (star_ne_zero.mpr ha)
    have hInner : ⟪P (F j (σ : ℂ)), v⟫_ℂ = ⟪F j (σ : ℂ), P v⟫_ℂ := hSym _ v
    have hZero : ⟪F j (σ : ℂ), P v⟫_ℂ = 0 := hInner.symm.trans hPj
    rw [hFix v hv] at hZero
    exact inner_eq_zero_symm.mp hZero

end WP.V5.Stage1.EisensteinResidualClassical
