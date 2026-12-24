import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicGraphPointwise

/-! The continued physical graph gives an analytic representative for the literal
height-one scattering coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter MeasureTheory Metric Set
open scoped Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- A regular joint graph germ yields the actual analytic height-one entry
and identifies it with the original outgoing coefficient as a punctured germ. -/
theorem original_scattering_height_one_analytic_of_graph
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    {E : Fin C.count → ℂ → Q → ℂ} (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T : ℝ} (hT : ∀ l, C.height l < T)
    (hCut : ∀ l s (t : ℝ), t ∈ Icc 0 1 →
      originalIncomingCuspWave Γ C l s T
        (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩) = 0)
    (β : ℂ → Fin C.count → ℂ) (P : ℂ → V × V) (s₀ : ℂ)
    (hGraph : ∀ᶠ s in 𝓝[≠] s₀, P s ∈ (laplacian Γ hG).graph)
    (W : ℂ → (V × V) × (Fin C.count → ℂ)) (hW : AnalyticAt ℂ W s₀)
    (hWg : (fun s => (P s, β s)) =ᶠ[𝓝[≠] s₀] W)
    (L : (V × V) →L[ℂ] ℂ)
    (hL : ∀ (r : V × V), r ∈ (laplacian Γ hG).graph → ∀ u : Q → ℂ, Continuous u →
      u =ᵐ[μ] (r.1 : Q → ℂ) →
      L r = ∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩))
    (hLg : (fun s => L (P s) - if i = j then 1 else 0) =ᶠ[𝓝[≠] s₀] (fun s => β s i))
    (ℓ : Q → (V × V) →L[ℂ] ℂ)
    (hℓ : ∀ (p : Q) (r : V × V), r ∈ (laplacian Γ hG).graph → ∀ u : Q → ℂ, Continuous u →
      u =ᵐ[μ] (r.1 : Q → ℂ) → ℓ p r = u p)
    (hℓg : ∀ (p : Q) (a : ℂ),
      (fun s => ℓ p (P s) + originalIncomingCuspWave Γ C j s T p +
        ∑ l, β s l * originalIncomingCuspWave Γ C l (1-s) T p) =ᶠ[𝓝[≠] a] (fun s => E j s p)) :
    AnalyticAt ℂ (fun s => scatteringMatrix Γ C E s i j) s₀ ∧
      (fun s => scatteringMatrix Γ C E s i j) =ᶠ[𝓝[≠] s₀] (fun s => β s i) := by
  classical
  let A := laplacian Γ hG
  let G (s : ℂ) := (W s).1
  let Vary (s : ℂ) := L (G s) - if i = j then 1 else 0
  have hG₀ : AnalyticAt ℂ G s₀ := analyticAt_fst.comp hW
  have hVary : AnalyticAt ℂ Vary s₀ := ((L.analyticAt (G s₀)).comp hG₀).sub analyticAt_const
  have hWGraph₀ : G s₀ ∈ A.graph := by
    apply (laplacian_isClosed Γ hG).mem_of_tendsto (b := 𝓝[≠] s₀) hG₀.continuousAt.continuousWithinAt
    filter_upwards [hGraph,hWg] with s hs he
    change (W s).1 ∈ A.graph
    rw [←congrArg Prod.fst he]
    exact hs
  have hOff : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → P s ∈ A.graph ∧ (P s, β s) = W s := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hGraph.and hWg)] with s hs hne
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
  have hLiteral : (fun s => scatteringMatrix Γ C E s i j) =ᶠ[𝓝 s₀] Vary := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with s hs
    have hGMem : G s ∈ A.graph := by
      by_cases hn : s = s₀
      · simpa only [hn] using hWGraph₀
      · obtain ⟨hg, he⟩ := (hBall s hs).2 hn
        change (W s).1 ∈ A.graph
        rw [←congrArg Prod.fst he]
        exact hg
    obtain ⟨u,hu,hU⟩ := actual_graph_pair_has_continuous_representative Γ hG (G s) hGMem
    change (∫ t in Icc (0 : ℝ) 1,
      E j s (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩)) -
      (if i = j then 1 else 0) = _
    unfold Vary
    rw [hL (G s) hGMem u hu hU]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hOn s hs, hℓ _ (G s) hGMem u hu hU]
    simp only [hCut _ _ t ht, mul_zero, Finset.sum_const_zero, add_zero]
  refine ⟨hVary.congr hLiteral.symm, ?_⟩
  filter_upwards [hLiteral.filter_mono nhdsWithin_le_nhds,hWg,hLg] with s hs hw he
  exact hs.trans (show Vary s = β s i by simpa only [Vary,G,←hw] using he)

#print axioms original_scattering_height_one_analytic_of_graph

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
