import Papers.WP.Proof.Spectral.EisensteinResidue.IsolatedGraphResolvent
import Papers.WP.Proof.Spectral.EisensteinResidue.RealAxisGerm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicGraphPointwise
import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion

/-! The residue of the original prescribed Eisenstein function is the
orthogonal projection of its literal compact cusp force. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The original rescaled eigenfunction remainders have a joint analytic
actual graph limit at a real energy strictly below the cusp threshold. -/
theorem exists_actual_eisenstein_residue_graph_limit
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    {T : ℝ} (hT : ∀ j, C.height j<T)
    (σ : ℝ) (hσ : 1/2<σ) (hσ₁ : σ≤1) :
    ∃ (P : V →L[ℂ] V) (F : Fin C.count → ℂ → V) (U : Fin C.count → ℂ → V × V),
      IsSelfAdjoint P ∧
      (∀ x, P x∈eigenspace (laplacian Γ hG) (σ*(1-σ))) ∧
      (∀ x∈eigenspace (laplacian Γ hG) (σ*(1-σ)), P x=x) ∧
      (∀ i s, AnalyticAt ℂ (F i) s ∧
        (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T) ∧
      (∀ j, AnalyticAt ℂ (U j) (σ:ℂ)) ∧
      (∀ j, (U j (σ:ℂ)).1 = -(2*(σ:ℂ)-1)⁻¹ • P (F j (σ:ℂ))) ∧
      (∀ j, U j (σ:ℂ) ∈ (laplacian Γ hG).graph) ∧
      (∀ j, ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 →
        U j s∈(laplacian Γ hG).graph ∧
        ((U j s).1 : Q→ℂ) =ᵐ[μ]
          (s-(σ:ℂ)) • (E j s-originalIncomingCuspWave Γ C j s T)) ∧
      ∀ j, ∀ᵐ p ∂μ, Tendsto (fun z : ℂ => (z-(σ:ℂ))*E j z p) (𝓝[≠] (σ:ℂ))
        (𝓝 ((U j (σ:ℂ)).1 p)) := by
  let A := laplacian Γ hG
  let v : ℝ := σ*(1-σ)
  let Λ (s : ℂ) := s*(1-s)
  have hv0 : 0≤v := mul_nonneg (by linarith) (sub_nonneg.mpr hσ₁)
  have hvq : v<1/4 := by dsimp [v]; nlinarith [sq_pos_of_ne_zero (show σ-1/2≠0 by linarith)]
  haveI : IsFiniteMeasure μ := ⟨hArea.lt_top⟩
  have hvEss : v∉essentialRealSpectrum A := fun h => (not_le_of_gt hvq)
    (actual_essentialRealSpectrum_subset_quarter_ray Γ hG h)
  obtain ⟨P,R,hP,hPRange,hFix,hR,hRes⟩ := exists_actual_graph_resolvent_laurent A
    (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) (laplacian_nonnegative Γ hG) v hv0 hvEss
  have hg (j : Fin C.count) := exists_entire_actual_cusp_force Γ C j hArea (hT j)
  choose F hFA hF using hg
  let d (s : ℂ) := s+(σ:ℂ)-1
  have hD0 : d (σ:ℂ)≠0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [d,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.one_re,Complex.zero_re] at he
    linarith
  have hDA : AnalyticAt ℂ d (σ:ℂ) := (analyticAt_id.add analyticAt_const).sub analyticAt_const
  have hΛA : AnalyticAt ℂ Λ (σ:ℂ) := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  have hvΛ : Λ (σ:ℂ)=(v:ℂ) := by simp [Λ,v,Complex.ofReal_mul,Complex.ofReal_sub]
  have hFactor (s : ℂ) : (v:ℂ)-Λ s=(s-(σ:ℂ))*d s := by
    rw [←hvΛ]
    unfold Λ d
    ring
  have hDNear : ∀ᶠ s in 𝓝 (σ:ℂ), d s≠0 :=
    hDA.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hD0)
  let W (j : Fin C.count) (s : ℂ) := -((d s)⁻¹ • P (F j s)+(s-(σ:ℂ)) • R (Λ s) (F j s))
  let U (j : Fin C.count) (s : ℂ) := (W j s,Λ s • W j s-(s-(σ:ℂ)) • F j s)
  have hRA : AnalyticAt ℂ (fun s => R (Λ s)) (σ:ℂ) := by
    apply AnalyticAt.comp _ hΛA
    rwa [hvΛ]
  have hWA (j : Fin C.count) : AnalyticAt ℂ (W j) (σ:ℂ) := by
    have hPF := (P.analyticAt (F j (σ:ℂ))).comp (hFA j (σ:ℂ))
    have hEval := (ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear
      (R (Λ (σ:ℂ)),F j (σ:ℂ)) |>.comp₂ hRA (hFA j (σ:ℂ))
    exact (((hDA.inv hD0).smul hPF).add ((analyticAt_id.sub analyticAt_const).smul hEval)).neg
  have hUA (j : Fin C.count) : AnalyticAt ℂ (U j) (σ:ℂ) :=
    (hWA j).prod ((hΛA.smul (hWA j)).sub ((analyticAt_id.sub analyticAt_const).smul (hFA j (σ:ℂ))))
  have hU0 (j : Fin C.count) : (U j (σ:ℂ)).1 = -(2*(σ:ℂ)-1)⁻¹ • P (F j (σ:ℂ)) := by
    change -((d (σ:ℂ))⁻¹ • P (F j (σ:ℂ))+((σ:ℂ)-(σ:ℂ)) • R (Λ (σ:ℂ)) (F j (σ:ℂ))) = _
    rw [sub_self,zero_smul,add_zero,←neg_smul]
    congr 3
    unfold d
    ring
  have hUG (j : Fin C.count) : U j (σ:ℂ)∈A.graph := by
    have hEig : W j (σ:ℂ)∈eigenspace A v := by
      change (U j (σ:ℂ)).1∈eigenspace A v
      rw [hU0]
      exact (eigenspace A v).smul_mem _ (hPRange _)
    obtain ⟨hDom,hEq⟩ := (mem_eigenspace_iff A v _).mp hEig
    apply A.mem_graph_iff.mpr
    refine ⟨⟨_,hDom⟩,rfl,?_⟩
    change A ⟨_,hDom⟩=Λ (σ:ℂ) • W j (σ:ℂ)-((σ:ℂ)-(σ:ℂ)) • F j (σ:ℂ)
    simpa only [hvΛ,sub_self,zero_smul,sub_zero] using hEq
  have hLT : Tendsto Λ (𝓝[≠] (σ:ℂ)) (𝓝[≠] (v:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hvΛ ▸ hΛA.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [hDNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hns
    change Λ s≠(v:ℂ)
    exact fun h => mul_ne_zero (sub_ne_zero.mpr hns) hs (by rw [←hFactor,h,sub_self])
  have hNear (j : Fin C.count) : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 →
      U j s∈A.graph ∧ ((U j s).1 : Q→ℂ) =ᵐ[μ]
        (s-(σ:ℂ)) • (E j s-originalIncomingCuspWave Γ C j s T) := by
    have hS : ∀ᶠ s in 𝓝 (σ:ℂ), 1/2<s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ)
    filter_upwards [hLT.eventually hRes,hS.filter_mono nhdsWithin_le_nhds,
      hDNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hRes hs hds hne him
    have hSpec := actual_eisenstein_eigenvalue_resolvent Γ hG s hs him
    obtain ⟨hu,huP,huL⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hs him (hT j)
    let b := originalIncomingCuspWave Γ C j s T
    let Vres := partialResolvent A (Λ s) (-F j s)
    have hVres : huL.toLp (E j s-b)=Vres := by
      rw [show Vres= -(partialResolvent A (Λ s) (F j s)) from map_neg _ _]
      exact actual_resolvent_remainder_eq_of_smooth Γ C j hG (hT j) s hSpec (F j s) (hF j s)
        (E j s) hu huP huL
    have hFactor' : (s-(σ:ℂ))*((v:ℂ)-Λ s)⁻¹=(d s)⁻¹ := by
      rw [hFactor,mul_inv_rev]
      field_simp [sub_ne_zero.mpr hne,hds]
    have hW : W j s=(s-(σ:ℂ)) • Vres := by
      unfold Vres W
      rw [hRes hSpec,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        map_neg,map_neg,smul_add,smul_neg,smul_neg,smul_smul,hFactor']
      simp only [smul_neg,neg_add]
    obtain ⟨hD,hVE⟩ := partialResolvent_right A (Λ s) hSpec (-F j s)
    have hV : (Vres,Λ s • Vres-F j s)∈A.graph := by
      apply A.mem_graph_iff.mpr
      refine ⟨⟨_,hD⟩,rfl,?_⟩
      exact (sub_eq_iff_eq_add.mp hVE).trans (neg_add_eq_sub _ _)
    refine ⟨?_,?_⟩
    · have h := A.graph.smul_mem (s-(σ:ℂ)) hV
      change ((s-(σ:ℂ)) • Vres,(s-(σ:ℂ)) • (Λ s • Vres-F j s))∈A.graph at h
      simpa only [U,hW,smul_sub,smul_comm (s-(σ:ℂ)) (Λ s)] using h
    · change (W j s : Q→ℂ) =ᵐ[μ] (s-(σ:ℂ)) • (E j s-b)
      rw [hW,←hVres,←MemLp.toLp_const_smul]
      exact (huL.const_smul _).coeFn_toLp
  refine ⟨P,F,U,hP,hPRange,hFix,fun i s => ⟨hFA i s,hF i s⟩,hUA,hU0,hUG,hNear,fun j => ?_⟩
  obtain ⟨w,hw,hwAE⟩ := actual_graph_pair_has_continuous_representative Γ hG (U j (σ:ℂ)) (hUG j)
  have hPoint (p : Q) : Tendsto (fun z : ℂ => (z-(σ:ℂ))*E j z p) (𝓝[≠] (σ:ℂ)) (𝓝 (w p)) := by
    obtain ⟨L,hL⟩ := exists_actual_graph_point_evaluation Γ hG hArea p
    obtain ⟨L',hL',_⟩ := exists_extension_norm_eq A.graph L
    let g (s : ℂ) := L' (U j s)+(s-(σ:ℂ))*originalIncomingCuspWave Γ C j s T p
    have hg : AnalyticAt ℂ g (σ:ℂ) := ((L'.analyticAt (U j (σ:ℂ))).comp (hUA j)).add
      ((analyticAt_id.sub analyticAt_const).mul (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p (σ:ℂ)))
    have hgf : g (σ:ℂ)=w p := by
      have hl := (hL' ⟨U j (σ:ℂ),hUG j⟩).trans (hL ⟨U j (σ:ℂ),hUG j⟩ w hw hwAE)
      simpa only [g,sub_self,zero_mul,add_zero] using hl
    have hf : MeromorphicAt (fun z : ℂ => (z-(σ:ℂ))*E j z p) (σ:ℂ) :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.fun_mul ((hE.2.1 j p trivial).meromorphicAt)
    have hEq : (fun z : ℂ => (z-(σ:ℂ))*E j z p) =ᶠ[𝓝[≠] (σ:ℂ)] g := by
      apply real_axis_meromorphic_germ_eq_of_nonreal _ _ σ hf hg.meromorphicAt
      have hS : ∀ᶠ s in 𝓝 (σ:ℂ), 1/2<s.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ)
      filter_upwards [hNear j,hS.filter_mono nhdsWithin_le_nhds] with s hs hRe hIm
      obtain ⟨hGraph,hAe⟩ := hs hIm
      obtain ⟨hu,_,_⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hRe hIm (hT j)
      let b := originalIncomingCuspWave Γ C j s T
      have hCont : Continuous ((s-(σ:ℂ)) • (E j s-b)) :=
        ((continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn).sub
          (continuous_of_zeroExtendedLift_continuousOn Γ
            (original_incoming_cusp_wave_smooth Γ C j s (hT j)).continuousOn)).const_smul _
      have hl := (hL' ⟨U j s,hGraph⟩).trans (hL ⟨U j s,hGraph⟩ _ hCont hAe.symm)
      change (s-(σ:ℂ))*E j s p=L' (U j s)+(s-(σ:ℂ))*b p
      rw [hl]
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [←hgf]
    have hT : Tendsto g (𝓝[≠] (σ:ℂ)) (𝓝 (g (σ:ℂ))) := hg.continuousAt.continuousWithinAt
    exact hT.congr' hEq.symm
  filter_upwards [hwAE] with p hp
  rw [←hp]
  exact hPoint p

#print axioms exists_actual_eisenstein_residue_graph_limit

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
