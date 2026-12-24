import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMeromorphicScatteringFamily
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalGraphPoleRemoval

/-! A compactly supported pairing with the actual Eisenstein section is
analytic at every critical parameter, via the original closed graph germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The original normalized Eisenstein wave paired with a compact native
L² test function gives a regular analytic critical spectral coefficient. -/
theorem actual_eisenstein_compact_pairing_analyticAt_critical
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (f : Q → ℂ) (hf : MemLp f 2 μ)
    (hCut : ∀ i s p, conj (f p)*originalIncomingCuspWave Γ C i s T p=0)
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) :
    AnalyticAt ℂ (fun s => ∫ p,conj (f p)*E j s p ∂μ) s₀ ∧
    Integrable (fun p => conj (f p)*E j s₀ p) μ := by
  classical
  let A := laplacian Γ hG
  obtain ⟨B,P,F,hB,hPM,hForce,hGraph,hZero,hEq,hRight⟩ :=
    exists_original_meromorphic_scattering_family Γ C hG hArea E hE hT hYT hY hDeep
  let β (s : ℂ) (i : Fin C.count) := B s i j
  let Pj (s : ℂ) := P s j
  have hGraphj (s : ℂ) := (hGraph s).mono fun _ h => h j
  obtain ⟨W,hW,hWg⟩ := original_critical_eisenstein_graph_and_coefficients_extend Γ C hG hArea
    E hE j hT hYT hY hDeep F (fun i s => (hForce i s).1) β (fun i => hB i j)
    Pj (hPM j) hGraphj (fun s => hZero s j) (fun s => hEq s j) (hRight j) s₀ hs₀
  obtain ⟨ℓ,hℓ,hℓg⟩ := exists_meromorphic_graph_eisenstein_point_evaluations Γ C hG hArea
    E hE j hT β (fun i => hB i j) Pj (hPM j) hGraphj (hRight j)
  let G (s : ℂ) := (W s).1
  let U (s : ℂ) := (G s).1
  let Vary (s : ℂ) := ⟪hf.toLp f,U s⟫_ℂ
  have hG₀ : AnalyticAt ℂ G s₀ := analyticAt_fst.comp hW
  have hU₀ : AnalyticAt ℂ U s₀ := analyticAt_fst.comp hG₀
  have hVary : AnalyticAt ℂ Vary s₀ := ((innerSL ℂ (hf.toLp f)).analyticAt (U s₀)).comp hU₀
  have hWGraph₀ : G s₀ ∈ A.graph := by
    apply (laplacian_isClosed Γ hG).mem_of_tendsto (b := 𝓝[≠] s₀) hG₀.continuousAt.continuousWithinAt
    filter_upwards [hGraphj s₀,hWg] with s hs he
    change (W s).1 ∈ A.graph
    rw [←congrArg Prod.fst he]
    exact hs
  have hOff : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → Pj s ∈ A.graph ∧ (Pj s, β s) = W s := by
    filter_upwards [eventually_nhdsWithin_iff.mp ((hGraphj s₀).and hWg)] with s hs hne
    exact hs (by simpa only [mem_compl_iff, mem_singleton_iff] using hne)
  obtain ⟨r,hr,hBall⟩ := eventually_nhds_iff_ball.mp (hW.eventually_analyticAt.and hOff)
  have hOn : ∀ s ∈ ball s₀ r, ∀ p : Q, E j s p =
      ℓ p (G s) + originalIncomingCuspWave Γ C j s T p +
        ∑ l, (W s).2 l * originalIncomingCuspWave Γ C l (1-s) T p := by
    intro s hs p
    let f (z : ℂ) := ℓ p (G z) + originalIncomingCuspWave Γ C j z T p +
      ∑ l, (W z).2 l * originalIncomingCuspWave Γ C l (1-z) T p
    have hAN := (hBall s hs).1
    have hGa : AnalyticAt ℂ G s := analyticAt_fst.comp hAN
    have hBa (l : Fin C.count) : AnalyticAt ℂ (fun z => (W z).2 l) s := by
      let K : (V × V) × (Fin C.count → ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℂ _ _)
      exact (K.analyticAt (W s)).comp hAN
    have hfa : AnalyticAt ℂ f s := (((ℓ p).analyticAt (G s)).comp hGa).add
      (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p s) |>.add
      (Finset.analyticAt_fun_sum Finset.univ fun l _ => (hBa l).mul
        ((original_incoming_cusp_wave_analyticAt Γ C l (hT l) p (1-s)).comp
          (analyticAt_const.sub analyticAt_id)))
    have hNear : ∀ᶠ z in 𝓝[≠] s, z ∈ ball s₀ r ∧ z ≠ s₀ := by
      have hN : ∀ᶠ z in 𝓝[≠] s, z ∈ ball s₀ r :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs)
      by_cases h : s = s₀
      · subst s
        have hZ : ∀ᶠ z in 𝓝[≠] s₀, z ≠ s₀ := by
          change ({s₀} : Set ℂ)ᶜ ∈ 𝓝[≠] s₀
          exact self_mem_nhdsWithin
        exact hN.and hZ
      · exact hN.and (nhdsWithin_le_nhds ((isOpen_ne_fun continuous_id continuous_const).mem_nhds h))
    have hAgree : f =ᶠ[𝓝[≠] s] (fun z => E j z p) := by
      filter_upwards [hNear,hℓg p s] with z hz he
      have hEq := ((hBall z hz.1).2 hz.2).2
      simpa only [f,G,←hEq] using he
    exact ((hfa.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hE.2.1 j p (mem_univ s))).mp hAgree).eq_of_nhds.symm
  have hRead (s : ℂ) (hs : s∈ball s₀ r) :
      (fun p => conj (f p)*E j s p) =ᵐ[μ]
        (fun p => ⟪(hf.toLp f : Q→ℂ) p,(U s : Q→ℂ) p⟫_ℂ) := by
    have hGMem : G s ∈ A.graph := by
      by_cases hn : s = s₀
      · simpa only [hn] using hWGraph₀
      · obtain ⟨hg, he⟩ := (hBall s hs).2 hn
        change (W s).1 ∈ A.graph
        rw [←congrArg Prod.fst he]
        exact hg
    obtain ⟨u,hu,hU⟩ := actual_graph_pair_has_continuous_representative Γ hG (G s) hGMem
    filter_upwards [hf.coeFn_toLp,hU] with p hfP hUP
    rw [hOn s hs, hℓ p (G s) hGMem u hu hU,hfP,RCLike.inner_apply]
    change conj (f p)*(u p+originalIncomingCuspWave Γ C j s T p+
      ∑ i,(W s).2 i * originalIncomingCuspWave Γ C i (1-s) T p) = _
    rw [mul_add,mul_add,Finset.mul_sum,hCut j s p]
    have hSum (i : Fin C.count) : conj (f p)*((W s).2 i*originalIncomingCuspWave Γ C i (1-s) T p)=0 := by
      rw [mul_left_comm,hCut i (1-s) p,mul_zero]
    simp only [hSum,Finset.sum_const_zero,add_zero]
    rw [hUP,mul_comm]
  have hLiteral : (fun s => ∫ p,conj (f p)*E j s p ∂μ) =ᶠ[𝓝 s₀] Vary := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with s hs
    exact (integral_congr_ae (hRead s hs)).trans (MeasureTheory.L2.inner_def _ _).symm
  exact ⟨hVary.congr hLiteral.symm,
    (MeasureTheory.L2.integrable_inner (hf.toLp f) (U s₀)).congr (hRead s₀ (mem_ball_self hr)).symm⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
