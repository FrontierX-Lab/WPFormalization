import Papers.WP.Proof.HigherOrder.V5ExponentialPathReferenceBounds

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma normalized_path_profile_bound (C B m σ gap a : ℝ) (M j : ℕ) (d : List ℕ) (v : ℂ)
    (hC : 0 < C) (hB : 0 < B) (hm : 0 < m) (hgap : 0 < gap)
    (hM : 2 ≤ M) (ha : a ∈ Ioc (0:ℝ) gap) (hd : 1 ≤ d.length)
    (hv : ‖v‖ ≤ C*B^j*(d.length+m*j)^j*Real.exp (σ*d.sum)) :
    ‖v‖/(pathWeight M d.length j a^j*Real.exp ((σ+a)*d.sum)) ≤
      C*(B*max 1 (m*gap/2))^j := by
  have hdR : (0:ℝ) < d.length := by exact_mod_cast hd
  have hap : 0 < a := ha.1
  have hW : 0 < pathWeight M d.length j a := by unfold pathWeight;positivity
  apply (div_le_iff₀ (mul_pos (pow_pos hW _) (Real.exp_pos _))).mpr
  calc
    _ ≤ C*B^j*(max 1 (m*gap/2)*pathWeight M d.length j a)^j*
        Real.exp ((σ+a)*d.sum) := by
      apply hv.trans
      gcongr
      · exact exponential_path_scale_comparison gap m a M d.length j hgap hm hM ha
      · linarith [ha.1]
    _ = _ := by rw [mul_pow,mul_pow];ring

lemma normalized_path_scalar_bound (C B m gap a : ℝ) (M p j : ℕ) (v : ℂ)
    (hC : 0 < C) (hB : 0 < B) (hm : 0 < m) (hgap : 0 < gap)
    (hM : 2 ≤ M) (ha : a ∈ Ioc (0:ℝ) gap) (hp : 1 ≤ p)
    (hv : ‖v‖ ≤ C*B^j*(p+m*j)^j) :
    ‖v‖/pathWeight M p j a^j ≤ C*(B*max 1 (m*gap/2))^j := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hap : 0 < a := ha.1
  have hW : 0 < pathWeight M p j a := by unfold pathWeight;positivity
  apply (div_le_iff₀ (pow_pos hW _)).mpr
  calc
    _ ≤ C*B^j*(max 1 (m*gap/2)*pathWeight M p j a)^j := by
      apply hv.trans
      gcongr
      exact exponential_path_scale_comparison gap m a M p j hgap hm hM ha
    _ = _ := by rw [mul_pow,mul_pow];ring

lemma raw_path_sup_uniform_geometric (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ j : ℕ, ∀ row : FourRow,
      rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row ≤ ENNReal.ofReal (C*B^j) := by
  obtain ⟨C,B,m,hC,hB,hm,hprofile,hscalar⟩ := reference_exponential_coefficient_bounds P σ0 hσ0
    (hσ01.trans hσρ)
  let D : ℝ := max 1 (m*(σ1-σ0)/2)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,B*D,hC,mul_pos hB hD,?_⟩
  intro M hM j row
  have hgap : 0 < σ1-σ0 := sub_pos.mpr hσ01
  cases row with
  | profile =>
    simp only [rawPathCoefficientSup]
    refine iSup_le (fun a => iSup_le (fun ha => iSup_le (fun d => iSup_le (fun hd =>
      iSup_le (fun z => iSup_le (fun hz => ?_))))))
    exact ENNReal.ofReal_le_ofReal (normalized_path_profile_bound C B m σ0 (σ1-σ0) a M j d _
      hC hB hm hgap hM ha hd (hprofile j d z hz))
  | cusp =>
    simp only [rawPathCoefficientSup]
    refine iSup_le (fun a => iSup_le (fun ha => iSup_le (fun p => iSup_le (fun hp =>
      iSup_le (fun z => iSup_le (fun hz => ?_))))))
    have hb := (le_add_of_nonneg_right (norm_nonneg _)).trans (hscalar j p hp z hz)
    exact ENNReal.ofReal_le_ofReal (normalized_path_scalar_bound C B m (σ1-σ0) a M p j _
      hC hB hm hgap hM ha hp hb)
  | genus =>
    simp only [rawPathCoefficientSup]
    refine iSup_le (fun a => iSup_le (fun ha => iSup_le (fun p => iSup_le (fun hp =>
      iSup_le (fun z => iSup_le (fun hz => ?_))))))
    have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (hscalar j p (by omega) z hz)
    exact ENNReal.ofReal_le_ofReal (normalized_path_scalar_bound C B m (σ1-σ0) a M p j _
      hC hB hm hgap hM ha (by omega) hb)
  | descent =>
    simp only [rawPathCoefficientSup]
    refine iSup_le (fun a => iSup_le (fun ha => iSup_le (fun z => iSup_le (fun hz => ?_))))
    have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (hscalar j 1 le_rfl z hz)
    exact ENNReal.ofReal_le_ofReal (normalized_path_scalar_bound C B m (σ1-σ0) a M 1 j _
      hC hB hm hgap hM ha le_rfl hb)

lemma raw_path_sup_ne_top (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M : ℕ) (hM : 2 ≤ M) (j : ℕ) (row : FourRow) :
    rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row ≠ ⊤ := by
  obtain ⟨C,B,_hC,_hB,hbound⟩ := raw_path_sup_uniform_geometric P σ0 σ1 hσ0 hσ01 hσρ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound M hM j row)

end WP.HigherOrder.V5
