import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormResidual
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingModeIndependence
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightEisensteinForm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasForm

/-! The literal outgoing columns are separated by tests in the full
original completed form at every nonreal right spectral value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Filter Set MeasureTheory Matrix
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

/-- If all completed tests annihilate a combination of outgoing columns,
then it is an actual L² solution at a nonreal spectral value. Vanishing of
that vector and the cusp means forces every outgoing coefficient to vanish. -/
theorem original_outgoing_residual_columns_separated
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (s : ℂ) (hS : (1-s).re<1/2) (heigenvalue : (s*(1-s)).im≠0)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (F : Fin C.count → V)
    (hF : ∀ i, (F i : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i (1-s) T)
    (X : Fin C.count → originalZeroMeanAtlasForm Γ C hArea Y hDeep)
    (β : Fin C.count → ℂ)
    (h : ∀ y : D,
      (fun i => originalCompleteFormResidual Γ (s*(1-s)) y ((X i : D),F i)) ⬝ᵥ β = 0) :
    β=0 := by
  classical
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  let b (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  let Z := originalZeroMeanAtlasForm Γ C hArea Y hDeep
  let x : Z := ∑ i,β i • X i
  let f : V := ∑ i,β i • F i
  have hPair : (((x : Z) : D),f) = ∑ i,β i • ((X i : D),F i) := by
    apply Prod.ext <;> simp [x,f,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,Submodule.coe_sum]
  have hxG : (J (x : D),eigenvalue • J (x : D)-f) ∈ A.graph := by
    apply original_graph_of_complete_form_residual_zero Γ hG
    intro y
    rw [hPair,map_sum]
    simpa only [map_smul,smul_eq_mul,dotProduct,mul_comm] using h y
  have hOut (i : Fin C.count) := original_outgoing_cusp_profile_closed_graph Γ C i hG (1-s) hS
    (hT i) (F i) (hF i)
  choose hb hBG using hOut
  let B (i : Fin C.count) := (hb i).toLp (b i)
  have hSwap : (1-s)*(1-(1-s))=eigenvalue := by unfold eigenvalue; ring
  have hB (i : Fin C.count) : (B i,eigenvalue • B i+F i) ∈ A.graph := by
    simpa only [hSwap] using hBG i
  let S (i : Fin C.count) : V × V := β i • (B i,eigenvalue • B i+F i)
  have hL : (∑ i,S i) ∈ A.graph := A.graph.sum_mem (fun i _ => A.graph.smul_mem (β i) (hB i))
  let v := J (x : D)+∑ i,β i • B i
  have hV : (v,eigenvalue • v) ∈ A.graph := by
    have hPL : (J (x : D),eigenvalue • J (x : D)-f) + (∑ i,S i) = (v,eigenvalue • v) := by
      apply Prod.ext
      · simp only [Prod.fst_add,Prod.fst_sum,S,Prod.smul_fst,v]
      · simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,S,Prod.smul_fst,
        Prod.smul_snd,v,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
        have hComm (i : Fin C.count) : β i • eigenvalue • B i = eigenvalue • β i • B i := smul_comm _ _ _
        simp only [hComm,f]
        abel
    exact hPL ▸ A.graph.add_mem hxG hL
  have hSpec : IsResolventAt A eigenvalue := actual_laplacian_has_nonreal_resolvent Γ hG _ heigenvalue
  obtain ⟨z,hz,hzA⟩ := A.mem_graph_iff.mp hV
  have hv : v=0 := by
    have hz' : (z : V)=v := hz
    have hSolve := partialResolvent_left A eigenvalue hSpec z
    rw [hzA,hz',sub_self,map_zero] at hSolve
    exact hSolve.symm
  obtain ⟨hBsum,hBsumEq⟩ := toLp_original_finite_mode_sum Γ C b hb β
  have hBC : ∑ i,β i • B i = -J (x : D) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [v,add_comm] using hv
  have hMem : hBsum.toLp _ ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep := by
    rw [hBsumEq,hBC]
    exact (originalZeroMeanAtlasSubspace Γ C hArea Y hDeep).neg_mem x.property
  have hDeep' : 1/(2*Real.sinh (1/4)) < (Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
  have hZero := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' _ hBsum).mp
    (by simpa only [inv_inv] using hMem)
  exact original_cutoff_mode_sum_coefficients_zero_of_zero_means Γ C (1-s) β hT hYT hY hZero

#print axioms original_outgoing_residual_columns_separated

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
