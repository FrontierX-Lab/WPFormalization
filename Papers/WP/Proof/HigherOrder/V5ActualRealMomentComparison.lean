import Papers.WP.Proof.HigherOrder.V5ActualMGFIdentities
import Papers.WP.Proof.Analysis.V5RealLogChartBounds
import Papers.WP.Proof.Volumes.LeadingMarkedComparison

/-! Actual real exponential moments and their comparison with the proved
leading marked model. All comparison bounds are instantiated from existing
proved errors in the final theorem, never retained as new public premises. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.V5.Stage1.CoefficientLaw Set Filter
open scoped Topology

def momentSeries (P : PsiTheory) (g p : ℕ) (x μ σ u : ℝ) : ℝ :=
  ∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)

def modelMoment (g p : ℕ) (x μ σ u : ℝ) : ℝ :=
  Real.exp (-μ*u/σ)*markedModel g p (inverseY (x*Real.exp (u/σ)))/markedModel g p (inverseY x)

lemma momentSeries_complex_trace (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    realCenteredMarkedGenerating P g p x μ σ (u:ℂ) = (momentSeries P g p x μ σ u:ℂ) := by
  rw [realCenteredMarkedGenerating_real P g p hs x μ σ u ⟨hx.1.le,hx.2⟩ ⟨hxt.1.le,hxt.2⟩,
    momentSeries,(actual_centered_mgf_hasSum P g p x μ σ u hxt).tsum_eq]

lemma modelMoment_pos (g p : ℕ) (hs : Stable g p) (x μ σ u : ℝ)
    (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) : 0 < modelMoment g p x μ σ u := by
  have h0 := markedModel_pos_parameter g p hs _ (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have ht := markedModel_pos_parameter g p hs _
    (inverseY_branch _ ⟨hxt.1.le,hxt.2⟩).1
  unfold modelMoment
  positivity

lemma momentSeries_pos (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) : 0 < momentSeries P g p x μ σ u := by
  rw [momentSeries,(actual_centered_mgf_hasSum P g p x μ σ u hxt).tsum_eq]
  have h0 := markedF_positive_cusp_weight P g p hp hs x ⟨hx.1.le,hx.2⟩
  have ht := markedF_positive_cusp_weight P g p hp hs _ ⟨hxt.1.le,hxt.2⟩
  positivity

lemma momentSeries_model_ratio (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    momentSeries P g p x μ σ u = modelMoment g p x μ σ u*
      ((1+markedLeadingError P g p (x*Real.exp (u/σ)))/(1+markedLeadingError P g p x)) := by
  have he := real_centered_marked_leading_identity P g p hp hs x μ σ u
    ⟨hx.1.le,hx.2⟩ ⟨hxt.1.le,hxt.2⟩
  rw [momentSeries_complex_trace P g p hs x μ σ u hx hxt,←Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

private lemma scalar_leading_ratio (e₀ e₁ ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (h0 : |e₀| ≤ ε) (h1 : |e₁| ≤ ε) :
    0 < (1+e₁)/(1+e₀) ∧ |(1+e₁)/(1+e₀)-1| ≤ 4*ε ∧
      |Real.log ((1+e₁)/(1+e₀))| ≤ 4*ε := by
  have hp0 : 0 < 1+e₀ := by linarith [(abs_le.mp h0).1]
  have hp1 : 0 < 1+e₁ := by linarith [(abs_le.mp h1).1]
  refine ⟨div_pos hp1 hp0,?_,?_⟩
  · have he : (1+e₁)/(1+e₀)-1=(e₁-e₀)/(1+e₀) := by field_simp; ring
    rw [he,abs_div,abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    have hn : |e₁-e₀| ≤ 2*ε := (abs_sub _ _).trans (by linarith)
    have hden : 1/2 ≤ 1+e₀ := by linarith [(abs_le.mp h0).1]
    nlinarith
  · rw [Real.log_div hp1.ne' hp0.ne']
    have hl0 := abs_log_one_add_le_two e₀ (h0.trans hsmall)
    have hl1 := abs_log_one_add_le_two e₁ (h1.trans hsmall)
    exact (abs_sub _ _).trans (by linarith)

lemma actual_leading_log_residual_bound (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (E : ℝ) (hE : 0 < E) (hh : 0 < (complexity g p:ℝ)) (hsmall : 2*E ≤ (complexity g p:ℝ))
    (hrel : ∀ y ∈ Ico (0:ℝ) xCritical, |markedLeadingError P g p y| ≤ E/(complexity g p:ℝ))
    (x μ σ u : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hxt : x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical) :
    |momentSeries P g p x μ σ u/modelMoment g p x μ σ u-1| ≤ 4*E/(complexity g p:ℝ) ∧
    |Real.log (momentSeries P g p x μ σ u)-Real.log (modelMoment g p x μ σ u)| ≤
      4*E/(complexity g p:ℝ) := by
  have he := scalar_leading_ratio (markedLeadingError P g p x)
    (markedLeadingError P g p (x*Real.exp (u/σ))) (E/(complexity g p:ℝ)) (by positivity)
    ((div_le_iff₀ hh).mpr (by linarith)) (hrel x ⟨hx.1.le,hx.2⟩)
    (hrel _ ⟨hxt.1.le,hxt.2⟩)
  have hm := modelMoment_pos g p hs x μ σ u hx hxt
  constructor
  · rw [momentSeries_model_ratio P g p hp hs x μ σ u hx hxt,mul_div_cancel_left₀ _ hm.ne']
    exact he.2.1.trans_eq (by ring)
  · rw [momentSeries_model_ratio P g p hp hs x μ σ u hx hxt,
      Real.log_mul hm.ne' he.1.ne',add_sub_cancel_left]
    exact he.2.2.trans_eq (by ring)

end WP.V5.Stage1.CoefficientCLT
