import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicLeadingVector
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicGraphPointwise
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingModeIndependence

/-! Pointwise analyticity of the prescribed wave eliminates any joint
pole of the outgoing coefficients and original closed-graph response. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The closed graph and every outgoing coefficient extend analytically
through the critical parameter under the original pointwise normalization. -/
theorem original_critical_eisenstein_graph_and_coefficients_extend
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (F : Fin C.count → ℂ → V) (hF : ∀ i s, AnalyticAt ℂ (F i) s)
    (β : ℂ → Fin C.count → ℂ) (hβ : ∀ i, Meromorphic (fun s => β s i))
    (P : ℂ → V×V) (hP : Meromorphic P)
    (hPgraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, P s ∈ (laplacian Γ hG).graph)
    (hPzero : ∀ s, (P s).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hPforce : ∀ s, (P s).2=(s*(1-s)) • (P s).1-F j s-∑ i, β s i • F i (1-s))
    (hRight : ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
      ((P s).1 : Q→ℂ) =ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
        ∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T))
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) :
    ∃ W : ℂ → (V×V) × (Fin C.count→ℂ), AnalyticAt ℂ W s₀ ∧
      (fun s => (P s,β s)) =ᶠ[𝓝[≠] s₀] W := by
  classical
  haveI : NeBot (𝓝[≠] s₀) := inferInstance
  let K := originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
  let A := laplacian Γ hG
  let Z (s : ℂ) := (P s,β s)
  have hZ : MeromorphicAt Z s₀ := meromorphicAt_original_pair (hP s₀)
    (meromorphicAt_original_finite_vector fun i => hβ i s₀)
  rcases meromorphicAt_original_analytic_or_leading hZ with h|⟨n,G,hn,hGanalytic,hGne,hGerm⟩
  · exact h
  exfalso
  have hGPair : ContinuousAt (fun s => (G s).1) s₀ := continuous_fst.continuousAt.comp hGanalytic.continuousAt
  have hGFst : ContinuousAt (fun s => (G s).1.1) s₀ := continuous_fst.continuousAt.comp hGPair
  have hGSnd : ContinuousAt (fun s => (G s).1.2) s₀ := continuous_snd.continuousAt.comp hGPair
  have hGCoef (i : Fin C.count) : ContinuousAt (fun s => (G s).2 i) s₀ :=
    ((continuous_apply i).comp continuous_snd).continuousAt.comp hGanalytic.continuousAt
  have hGPair0 : (G s₀).1 ∈ A.graph := by
    apply (laplacian_isClosed Γ hG).mem_of_tendsto (b := 𝓝[≠] s₀) hGPair.continuousWithinAt
    filter_upwards [hPgraph s₀,hGerm] with z hz he
    have h := congrArg Prod.fst he
    change (z-s₀)^n • P z = (G z).1 at h
    rw [←h]
    exact A.graph.smul_mem _ hz
  have hGZero : (G s₀).1.1 ∈ K := by
    apply (original_zero_mean_atlas_subspace_isClosed Γ C hArea Y hDeep).mem_of_tendsto
      (b := 𝓝[≠] s₀) hGFst.continuousWithinAt
    filter_upwards [hGerm] with z hz
    have h := congrArg (fun v : (V×V) × (Fin C.count→ℂ) => v.1.1) hz
    change (z-s₀)^n • (P z).1 = (G z).1.1 at h
    rw [←h]
    exact K.smul_mem _ (hPzero z)
  obtain ⟨u,hu,hU⟩ := actual_graph_pair_has_continuous_representative Γ hG (G s₀).1 hGPair0
  obtain ⟨L,hEval,hAgree⟩ := exists_meromorphic_graph_eisenstein_point_evaluations Γ C hG hArea
    E hE j hT β hβ P hP hPgraph hRight
  have hPoleAtPoint (p : Q) :
      u p + ∑ i,(G s₀).2 i * originalIncomingCuspWave Γ C i (1-s₀) T p=0 := by
    let a (z : ℂ) := originalIncomingCuspWave Γ C j z T p
    let b (i : Fin C.count) (z : ℂ) := originalIncomingCuspWave Γ C i (1-z) T p
    let left (z : ℂ) := L p (G z).1 + ∑ i,(G z).2 i*b i z
    let right (z : ℂ) := (z-s₀)^n * (E j z p-a z)
    have ha : ContinuousAt a s₀ := (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p s₀).continuousAt
    have hb (i : Fin C.count) : ContinuousAt (b i) s₀ :=
      ((original_incoming_cusp_wave_analyticAt Γ C i (hT i) p (1-s₀)).comp
        (analyticAt_const.sub analyticAt_id)).continuousAt
    have hL : ContinuousAt left s₀ := ((L p).continuous.continuousAt.comp hGPair).add
      (tendsto_finsetSum Finset.univ fun i _ => (hGCoef i).mul (hb i))
    have hR : ContinuousAt right s₀ := ((continuousAt_id.sub continuousAt_const).pow n).mul
      ((hE.2.2.1 j p s₀ hs₀).continuousAt.sub ha)
    have hEq : left =ᶠ[𝓝[≠] s₀] right := by
      filter_upwards [hGerm,hAgree p s₀] with z hz he
      have hP' : (G z).1 = (z-s₀)^n • P z := (congrArg Prod.fst hz).symm
      have hB' (i : Fin C.count) : (G z).2 i = (z-s₀)^n * β z i :=
        (congrArg (fun q : (V×V) × (Fin C.count→ℂ) => q.2 i) hz).symm
      change L p (G z).1 + ∑ i,(G z).2 i*b i z = (z-s₀)^n*(E j z p-a z)
      rw [hP',map_smul,←he]
      simp only [hB',smul_eq_mul,←mul_assoc,←Finset.mul_sum,a,b]
      ring_nf
      rw [Finset.sum_mul]
    have he := tendsto_nhds_unique_of_eventuallyEq hL.continuousWithinAt hR.continuousWithinAt hEq
    simpa [left,right,hEval p (G s₀).1 hGPair0 u hu hU,hn.ne'] using he
  let w : Q→ℂ := ∑ i,(G s₀).2 i • originalIncomingCuspWave Γ C i (1-s₀) T
  have hwEq : w=-u := by
    funext p
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    simpa only [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hPoleAtPoint p
  have hWae : w=ᵐ[μ] ((-(G s₀).1.1 : V) : Q→ℂ) := by
    rw [hwEq]
    exact hU.neg.trans (Lp.coeFn_neg _).symm
  have hWL : MemLp w 2 μ := (memLp_congr_ae hWae).mpr (Lp.memLp _)
  have hWC : hWL.toLp w = -(G s₀).1.1 := Lp.ext (hWL.coeFn_toLp.trans hWae)
  have hWZeroMem : hWL.toLp w ∈ K := by
    rw [hWC]
    exact K.neg_mem hGZero
  have hDeep' : 1/(2*Real.sinh (1/4)) < (Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
  have hWZero := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' w hWL).mp
    (by simpa only [inv_inv] using hWZeroMem)
  have hB0 : (G s₀).2=0 := original_cutoff_mode_sum_coefficients_zero_of_zero_means Γ C (1-s₀)
    (G s₀).2 hT hYT hY hWZero
  have hW0 : w=0 := by simp [w,hB0]
  have hP0 : (G s₀).1.1=0 := by
    have hZ' : -(G s₀).1.1=0 := calc
      -(G s₀).1.1 = hWL.toLp w := hWC.symm
      _ = (MemLp.zero : MemLp (0 : Q→ℂ) 2 μ).toLp 0 :=
        MemLp.toLp_congr hWL MemLp.zero (EventuallyEq.of_eq hW0)
      _ = 0 := MemLp.toLp_zero _
    exact neg_eq_zero.mp hZ'
  let right (z : ℂ) := (z*(1-z)) • (G z).1.1 - (z-s₀)^n • F j z-
    ∑ i,(G z).2 i • F i (1-z)
  have hFout (i : Fin C.count) : ContinuousAt (fun z => F i (1-z)) s₀ :=
    (hF i (1-s₀)).continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have hRightC : ContinuousAt right s₀ :=
    ((((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).smul hGFst).sub
      (((continuousAt_id.sub continuousAt_const).pow n).smul (hF j s₀).continuousAt)).sub
      (tendsto_finsetSum Finset.univ fun i _ => (hGCoef i).smul (hFout i)))
  have hGSndEq : (fun s => (G s).1.2)=ᶠ[𝓝[≠] s₀] right := by
    filter_upwards [hGerm] with z hz
    have h₁ : (G z).1.1 = (z-s₀)^n • (P z).1 :=
      (congrArg (fun q : (V×V) × (Fin C.count→ℂ) => q.1.1) hz).symm
    have h₂ : (G z).1.2 = (z-s₀)^n • (P z).2 :=
      (congrArg (fun q : (V×V) × (Fin C.count→ℂ) => q.1.2) hz).symm
    have h₃ (i : Fin C.count) : (G z).2 i = (z-s₀)^n * β z i :=
      (congrArg (fun q : (V×V) × (Fin C.count→ℂ) => q.2 i) hz).symm
    change (G z).1.2 = (z*(1-z)) • (G z).1.1-(z-s₀)^n • F j z-∑ i,(G z).2 i • F i (1-z)
    rw [h₁,h₂,hPforce]
    simp only [h₃,smul_sub,Finset.smul_sum,mul_smul]
    rw [smul_comm ((z-s₀)^n) z,smul_comm ((z-s₀)^n) (1-z)]
  have hGSnd0 : (G s₀).1.2=0 := by
    have he := tendsto_nhds_unique_of_eventuallyEq hGSnd.continuousWithinAt hRightC.continuousWithinAt hGSndEq
    simpa [right,hP0,hB0,hn.ne'] using he
  apply hGne
  exact Prod.ext (Prod.ext hP0 hGSnd0) hB0

#print axioms original_critical_eisenstein_graph_and_coefficients_extend

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
