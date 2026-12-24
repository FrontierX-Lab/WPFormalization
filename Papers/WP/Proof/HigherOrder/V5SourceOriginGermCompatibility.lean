import Papers.WP.Proof.HigherOrder.V5ActualSourceFiniteModel

set_option maxHeartbeats 1200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma ordinary_source_origin_germs (p : ℕ) (Ω U : Set ℂ) (S Bc Yc S0 B0 : ℂ → ℂ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hS0 : AnalyticAt ℂ S0 0) (hB0 : AnalyticAt ℂ B0 0)
    (hSr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S0 t = (extractionS t:ℂ))
    (hBr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → B0 t = (extractionB p t:ℂ)) :
    S =ᶠ[𝓝 0] S0 ∧ Bc =ᶠ[𝓝 0] B0 := by
  have identity (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
      (he : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → f t = g t) : f =ᶠ[𝓝 0] g := by
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · convert! (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds using 1
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_compl_iff,mem_singleton_iff]
        exact_mod_cast ne_of_gt ht
    have hr : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f t = g t := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htp
      exact ht htp.le
    exact (hf.frequently_eq_iff_eventually_eq hg).mp (ht.frequently hr.frequently)
  obtain ⟨_hU,_hpre,_hUdisk,hcover,hS,hBc,_hYc,_hSz,_hSd,_hBz,_hYz,_hbranch,htrace⟩ := hsource
  have hzero : (0:ℂ) ∈ U := by
    simpa only [Complex.ofReal_zero] using hcover 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  constructor
  · apply identity S S0 (hS 0 hzero) hS0
    filter_upwards [hSr,eventually_lt_nhds WP.Analysis.xCritical_pos_parameter] with t ht htx ht0
    exact (htrace t ⟨ht0,htx⟩).1.trans (ht ht0).symm
  · apply identity Bc B0 (hBc 0 hzero) hB0
    filter_upwards [hBr,eventually_lt_nhds WP.Analysis.xCritical_pos_parameter] with t ht htx ht0
    exact (htrace t ⟨ht0,htx⟩).2.1.trans (ht ht0).symm

lemma ordinary_source_normalized_origin_coefficient (P : PsiTheory) (g p k : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc S0 B0 : ℂ → ℂ) (κ : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hS0 : AnalyticAt ℂ S0 0) (hB0 : AnalyticAt ℂ B0 0)
    (hSr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S0 t = (extractionS t:ℂ))
    (hBr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → B0 t = (extractionB p t:ℂ)) :
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k = (markedModel g p 0/Real.pi:ℂ)*
      WP.coeff (normalizedFiniteMarkedModel P g p S0 B0 L ⌊κ*(complexity g p:ℝ)⌋₊) k := by
  obtain ⟨hSe,hBe⟩ := ordinary_source_origin_germs p Ω U S Bc Yc S0 B0 hsource hS0 hB0 hSr hBr
  have he : normalizedFiniteMarkedModel P g p S Bc L ⌊κ*(complexity g p:ℝ)⌋₊ =ᶠ[𝓝 0]
      normalizedFiniteMarkedModel P g p S0 B0 L ⌊κ*(complexity g p:ℝ)⌋₊ := by
    filter_upwards [hSe,hBe] with z hs hb
    unfold normalizedFiniteMarkedModel
    rw [hs,hb]
  rw [source_finite_model_normalized_coefficient P g p k Ω U L S Bc Yc κ hsource,
    WP.Analysis.coeff_congr_of_eventuallyEq _ _ he k]

end WP.HigherOrder.V5
