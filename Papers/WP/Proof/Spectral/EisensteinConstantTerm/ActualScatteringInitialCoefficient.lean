import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualMeromorphicInitialWave
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringDeepReadout
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialScatteringSymmetry

/-! The meromorphic original graph recovers the initial scattering coefficient
directly at every initial parameter where it lies in the actual Laplacian graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal ContDiff BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

set_option maxHeartbeats 3600000 in
-- The graph and the finite sum of exact outgoing modes use the dependent L² casts.
theorem actual_graph_initial_scattering_coefficient
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i < T)
    (hYT : T + 1 ≤ Y) (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (s : ℂ) (hs : 1 < s.re) (β : Fin C.count → ℂ)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i z, (F i z : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (P : V × V) (hGraph : P ∈ (laplacian Γ hG).graph)
    (hZero : P.1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hForce : P.2 = (s * (1 - s)) • P.1 - F j s - ∑ i, β i • F i (1 - s)) :
    ∀ i, scatteringMatrix Γ C (originalInitialEisenstein Γ C) s i j = β i := by
  classical
  let A := laplacian Γ hG
  let eigenvalue := s * (1 - s)
  let E := originalInitialEisenstein Γ C
  let a := originalIncomingCuspWave Γ C j s T
  let b (i : Fin C.count) := originalIncomingCuspWave Γ C i (1 - s) T
  let u := E j s - a - ∑ i, β i • b i
  have hInit := original_initial_eisenstein_identification Γ C
  obtain ⟨hE,hPDE⟩ := original_initial_eisenstein_smooth_eigenfunction_of_initial Γ C E hInit j s hs
  have hEL : MemLp (E j s - a) 2 μ :=
    initial_eisenstein_minus_incoming_memLp_of_initial Γ C E hInit hArea j s hs (hT j)
  have hRes : IsResolventAt A eigenvalue := initial_eisenstein_parameter_resolvent Γ hG s hs
  have hELClass : hEL.toLp (E j s - a) = -(partialResolvent A eigenvalue (F j s)) :=
    actual_resolvent_remainder_eq_of_smooth Γ C j hG (hT j) s hRes (F j s)
      (hF j s) (E j s) hE hPDE hEL
  have hOpp : (1 - s).re < 1 / 2 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hMode (i : Fin C.count) :=
    original_outgoing_cusp_profile_closed_graph Γ C i hG (1 - s) hOpp (hT i)
      (F i (1 - s)) (hF i (1 - s))
  choose hb hBg using hMode
  let B (i : Fin C.count) : V := (hb i).toLp (b i)
  have hEigen : (1 - s) * (1 - (1 - s)) = eigenvalue := by unfold eigenvalue; ring
  have hBgraph (i : Fin C.count) : (B i, eigenvalue • B i + F i (1 - s)) ∈ A.graph := by
    simpa only [hEigen] using hBg i
  obtain ⟨hB,hBclass⟩ := toLp_original_finite_mode_sum Γ C b hb β
  let modes (i : Fin C.count) : V × V := β i • (B i, eigenvalue • B i + F i (1 - s))
  let x : V := P.1 + ∑ i, β i • B i
  have hJoin : (x, eigenvalue • x - F j s) ∈ A.graph := by
    have hSum : (∑ i, modes i) ∈ A.graph :=
      A.graph.sum_mem (fun i _ => A.graph.smul_mem (β i) (hBgraph i))
    have h := A.graph.add_mem hGraph hSum
    have heq : P + (∑ i, modes i) = (x, eigenvalue • x - F j s) := by
      apply Prod.ext
      · simp only [x, modes, Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
      · simp only [x, modes, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, hForce,
          smul_add, Finset.sum_add_distrib, Finset.smul_sum]
        have he (i : Fin C.count) : β i • eigenvalue • B i = eigenvalue • β i • B i := smul_comm _ _ _
        simp only [he]
        abel
    exact heq ▸ h
  obtain ⟨v,hv₀,hv₁⟩ := A.mem_graph_iff.mp hJoin
  have hLeft := partialResolvent_left A eigenvalue hRes v
  rw [hv₁,hv₀,sub_sub_cancel_left,map_neg] at hLeft
  have huL : MemLp u 2 μ := hEL.sub hB
  have hUclass : huL.toLp u = P.1 := by
    change (hEL.sub hB).toLp _ = _
    rw [MemLp.toLp_sub hEL hB,hELClass,hBclass,hLeft]
    exact add_sub_cancel_right P.1 _
  have hDeep' : 1 / (2 * Real.sinh (1 / 4)) < (Y⁻¹)⁻¹ := by
    simpa only [inv_inv] using hDeep
  have hTail : HasZeroTailMeans C Y⁻¹ u :=
    (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' u huL).mp
      (by simpa only [inv_inv, hUclass] using hZero)
  have ha : Continuous a := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C j s (hT j)).continuousOn
  have hc (i : Fin C.count) : Continuous (b i) := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C i (1 - s) (hT i)).continuousOn
  have hSum : Continuous (∑ i, β i • b i) := by
    rw [show (∑ i, β i • b i) = fun p => ∑ i, (β i • b i) p by
      funext p; exact Finset.sum_apply p _ _]
    exact continuous_finsetSum _ fun i _ => (hc i).const_smul (β i)
  have hu : Continuous u :=
    ((continuous_of_zeroExtendedLift_continuousOn Γ hE.continuousOn).sub ha).sub hSum
  intro i
  apply original_initial_scattering_eq_outgoing_of_zero_means_of_initial Γ C hInit i j s hs
    hT hYT hY β u hu hTail
  intro p
  simp only [u, b, a, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  abel

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
