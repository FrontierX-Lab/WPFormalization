import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.FactorialMajorant
import Papers.WP.Proof.Analysis.BoundaryFactorSeries

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma boundary_double_summable (p : ℕ) (L : Fin p→ℝ) (hL : ∀ i,0≤L i)
    (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) : Summable (boundaryDoubleWeight L Y) := by
  classical
  let L₀ : ℝ := ∑ i,L i
  have hL₀ : 0≤L₀ := Finset.sum_nonneg (fun i _ => hL i)
  obtain ⟨C,hC,hbound⟩ := boundary_all_moment_majorant_proof p 0 L₀ hL₀
  have hh := (hbound Y hY L (fun i => ⟨hL i,Finset.single_le_sum
    (fun j _ => hL j) (Finset.mem_univ i)⟩)).1
  simpa only [pow_zero,one_mul] using hh

lemma critical_boundary_weight (p : ℕ) (L : Fin p→ℝ)
    (ab : (Fin p→ℕ)×(Fin p→ℕ)) :
    boundaryDoubleWeight L y₀ ab =
      if ab.2=0 then ∏ i,(L i^2/(4*Real.pi^2)*y₀)^(ab.1 i)/
        ((ab.1 i).factorial*(ab.1 i).factorial) else 0 := by
  classical
  by_cases he : ab.2=0
  · rw [ite_eq_left he]
    unfold boundaryDoubleWeight
    simp only [he,Pi.zero_apply,Nat.add_zero,pow_zero,mul_one,show oddFactorial 0=1 by norm_num [oddFactorial],Nat.cast_one]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_pow]
  · rw [ite_eq_right he]
    have hi : ∃ i,ab.2 i≠0 := by
      by_contra hh
      push Not at hh
      exact he (funext hh)
    obtain ⟨i,hi⟩ := hi
    unfold boundaryDoubleWeight
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [boundary_weight_critical_root,zero_pow hi,mul_zero,zero_div]

lemma critical_boundary_double_sum (p : ℕ) (L : Fin p→ℝ) (hL : ∀ i,0≤L i) :
    HasSum (boundaryDoubleWeight L y₀) (∏ i,boundaryFactor y₀ (L i)) := by
  classical
  let f : Fin p→ℕ→ℝ := fun i a =>
    (L i^2/(4*Real.pi^2)*y₀)^a/(a.factorial*a.factorial)
  have hs (i : Fin p) : HasSum (f i) (boundaryFactor y₀ (L i)) := by
    have h := translationKernel_real_hasSum 0 (L i^2/(4*Real.pi^2)*y₀)
    rw [(boundary_factor_endpoints (L i)).2]
    have he : (Real.sqrt y₀:ℂ)*(L i:ℂ)/Real.pi=((L i/Real.pi*Real.sqrt y₀:ℝ):ℂ) := by push_cast;ring
    rw [he,Analysis.boundary_I₀_translation (L i) y₀ y₀_pos.le]
    simpa only [f,Nat.add_zero] using h
  have hn (i : Fin p) (a : ℕ) : 0≤f i a := by
    dsimp [f]
    exact div_nonneg (pow_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) y₀_pos.le) _) (by positivity)
  have htuple := summable_fin_tuple_product p f (fun i => (hs i).summable) hn
  have hf := boundary_double_summable p L hL y₀ ⟨y₀_pos.le,le_rfl⟩
  convert hf.hasSum using 1
  rw [hf.tsum_prod]
  simp_rw [critical_boundary_weight]
  simp only [tsum_ite_eq]
  rw [tsum_fin_tuple_product p f (fun i => (hs i).summable) hn]
  simp only [fun i => (hs i).tsum_eq]

lemma subcritical_boundary_double_sum (p : ℕ) (L : Fin p→ℝ) (hL : ∀ i,0≤L i)
    (Y : ℝ) (hY : Y∈Ico (0:ℝ) y₀) :
    HasSum (boundaryDoubleWeight L Y) (∏ i,boundaryFactor Y (L i)) := by
  let t : Fin p→ℝ := fun i => lengthTime (L i)
  have ht (i : Fin p) : 0≤t i := div_nonneg (sq_nonneg _) (by positivity)
  have hin (b : Fin p→ℕ) : HasSum (fun a => boundaryDoubleWeight L Y (a,b))
      (boundaryProfileWeight t Y b) := by
    simpa only [boundary_weight_subcritical L Y hY] using boundaryInsertionTerm_hasSum p t ht Y hY b
  let w : Fin p→ℕ→ℝ := fun i b => r Y^b/(oddFactorial b:ℝ)*realTranslationWeight (t i) b Y
  have hs (i : Fin p) : HasSum (w i) (boundaryFactor Y (L i)) :=
    Analysis.boundaryFactor_realTranslationWeight_hasSum Y (L i) hY
  have hn (i : Fin p) (b : ℕ) : 0≤w i b :=
    mul_nonneg (div_nonneg (pow_nonneg (r_pos Y hY).le _) (Nat.cast_nonneg _))
      (realTranslationWeight_nonneg (t i) (ht i) b Y hY.1)
  have ho := summable_fin_tuple_product p w (fun i => (hs i).summable) hn
  have he : (∑' b,boundaryProfileWeight t Y b)=∏ i,boundaryFactor Y (L i) := by
    change (∑' b : Fin p→ℕ,∏ i,w i (b i))=_
    rw [tsum_fin_tuple_product p w (fun i => (hs i).summable) hn]
    simp only [fun i => (hs i).tsum_eq]
  have hf := boundary_double_summable p L hL Y ⟨hY.1,hY.2.le⟩
  have hf' := hf.prod_symm
  have heq : (∑' ab,boundaryDoubleWeight L Y ab)=∑' b,∑' a,boundaryDoubleWeight L Y (a,b) := by
    rw [←(Equiv.prodComm (Fin p→ℕ) (Fin p→ℕ)).tsum_eq (boundaryDoubleWeight L Y)]
    exact hf'.tsum_prod
  convert hf.hasSum using 1
  rw [heq]
  simp_rw [(hin _).tsum_eq]
  exact he.symm

theorem boundary_double_weight_sum_proof (p : ℕ) (L : Fin p → ℝ)
    (hL : ∀ i, 0≤L i) (Y : ℝ) (hY : Y∈Icc (0 : ℝ) y₀) :
    HasSum (boundaryDoubleWeight L Y) (∏ i, boundaryFactor Y (L i)) := by
  by_cases he : Y=y₀
  · subst Y
    exact critical_boundary_double_sum p L hL
  · exact subcritical_boundary_double_sum p L hL Y ⟨hY.1,lt_of_le_of_ne hY.2 he⟩

end WP.V5.CoefficientsVolume
