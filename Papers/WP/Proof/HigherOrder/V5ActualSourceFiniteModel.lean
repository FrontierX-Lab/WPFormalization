import Papers.WP.Proof.HigherOrder.V5ActualOrdinaryMarkedSource
import Papers.WP.Proof.Analysis.CoefficientScaling

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma ordinary_source_inverse_eq_actual (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (S Bc Yc : ℂ → ℂ) (h : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    EqOn Yc (PositiveConvolution.planarInverse P) U := by
  obtain ⟨_hU,hpre,hUdisk,hcover,_hS,_hBc,hYc,_hS0,_hSd,_hBc0,_hY0,_hbranch,htrace⟩ := h
  have hc : xCritical/2 ∈ Ioo (0:ℝ) xCritical :=
    ⟨half_pos WP.Analysis.xCritical_pos_parameter,half_lt_self WP.Analysis.xCritical_pos_parameter⟩
  apply WP.Analysis.complex_identity_of_real_germ Yc (PositiveConvolution.planarInverse P) U
    (xCritical/2) hYc (fun z hz => PositiveConvolution.planarInverse_analyticAt P z
      (by simpa only [Metric.mem_ball,dist_zero_right] using hUdisk hz)) hpre (hcover _ ⟨hc.1.le,hc.2⟩)
  filter_upwards [isOpen_Ioo.mem_nhds hc] with t ht
  exact (htrace t ⟨ht.1.le,ht.2⟩).2.2.trans (PositiveConvolution.planarInverse_ofReal P t ⟨ht.1.le,ht.2⟩).symm

lemma source_finite_model_holomorphic (g p : ℕ) (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ)
    (S Bc Yc : ℂ → ℂ) (κ : ℝ)
    (h : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hL : ∀ j, AnalyticOnNhd ℂ (L j) Ω) :
    AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U := by
  obtain ⟨_hU,_hpre,_hUdisk,_hcover,hS,hBc,hYc,_hS0,_hSd,_hBc0,_hY0,hbranch,_htrace⟩ := h
  intro z hz
  unfold sourceFiniteModel
  exact ((analyticAt_const.mul ((analyticAt_const.mul (hS z hz)).cexp)).mul (hBc z hz)).mul
    ((finiteMarkedFactor_analyticOnNhd Ω L _ _ hL _ (hbranch z hz).1).comp (hYc z hz))

lemma source_finite_model_physical (P : PsiTheory) (g p : ℕ) (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ)
    (S Bc Yc : ℂ → ℂ) (κ : ℝ) (h : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hLr : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → L j Y = (markedCoefficient P p j Y:ℂ))
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    sourceFiniteModel g p L S Bc Yc κ x =
      ((markedModel g p (inverseY x)/Real.pi*
        realFiniteMarkedFactor P p (complexity g p) ⌊κ*(complexity g p:ℝ)⌋₊ (inverseY x):ℝ):ℂ) := by
  obtain ⟨_hU,_hpre,_hUdisk,_hcover,_hS,_hBc,_hYc,_hS0,_hSd,_hBc0,_hY0,_hbranch,htrace⟩ := h
  have hY := inverseY_branch x hx
  have hYc : inverseY x ∈ Icc (0:ℝ) y₀ := ⟨hY.1.1,hY.1.2.le⟩
  have hf : finiteMarkedFactor L (complexity g p) ⌊κ*(complexity g p:ℝ)⌋₊ (inverseY x:ℂ) =
      (realFiniteMarkedFactor P p (complexity g p) ⌊κ*(complexity g p:ℝ)⌋₊ (inverseY x):ℂ) := by
    simp only [finiteMarkedFactor,realFiniteMarkedFactor,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun j hj => by rw [hLr j (inverseY x) hYc])
  have hm := WP.Analysis.extraction_factorization_proof g p (inverseY x) hY.1
  rw [hY.2] at hm
  unfold sourceFiniteModel
  dsimp only
  rw [(htrace x hx).1,(htrace x hx).2.1,(htrace x hx).2.2,hf,hm]
  push_cast
  ring

lemma source_marked_function_physical (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ico (0:ℝ) xCritical) : sourceMarkedFunction P g p x = (markedF P g p x:ℂ) := by
  unfold sourceMarkedFunction markedF
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using PositiveConvolution.Phi_iteratedDeriv_real P g p x
      (by rw [abs_of_nonneg hx.1];exact hx.2)

lemma source_finite_model_normalized_germ (P : PsiTheory) (g p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (κ : ℝ)
    (h : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    sourceFiniteModel g p L S Bc Yc κ =ᶠ[𝓝 0]
      (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*
        normalizedFiniteMarkedModel P g p S Bc L ⌊κ*(complexity g p:ℝ)⌋₊ z) := by
  have he := ordinary_source_inverse_eq_actual P p Ω U S Bc Yc h
  have h0 : (0:ℂ) ∈ U := by
    simpa only [Complex.ofReal_zero] using h.2.2.2.1 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  filter_upwards [h.1.mem_nhds h0] with z hz
  unfold sourceFiniteModel normalizedFiniteMarkedModel
  rw [he hz]
  push_cast
  ring

lemma source_finite_model_normalized_coefficient (P : PsiTheory) (g p k : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (κ : ℝ)
    (h : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
      (markedModel g p 0/Real.pi:ℂ)*
        WP.coeff (normalizedFiniteMarkedModel P g p S Bc L ⌊κ*(complexity g p:ℝ)⌋₊) k := by
  rw [WP.Analysis.coeff_congr_of_eventuallyEq _ _ (source_finite_model_normalized_germ P g p Ω U L S Bc Yc κ h) k,
    WP.Analysis.coeff_const_mul]

end WP.HigherOrder.V5
