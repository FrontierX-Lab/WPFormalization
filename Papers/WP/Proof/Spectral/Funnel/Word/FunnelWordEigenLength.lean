import Papers.WP.Proof.Spectral.Funnel.Word.FunnelWordExpansion
import Papers.WP.Proof.Geometry.HyperbolicClassification

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelWordProof
open Set Real WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial.Classification
open scoped MatrixGroups

lemma wordCost_lower (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) :
    κ^(2*xs.length)≤wordCost κ xs := by
  induction xs with
  | nil => simp [wordCost]
  | cons p xs ih =>
    have hp:=hxs p (by simp)
    have ht : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2| := fun p hp => hxs p (by simp [hp])
    have ha : 1≤|p.1*p.2| := by
      rw [abs_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
    change κ^(2*(xs.length+1))≤κ^2*|p.1*p.2| *wordCost κ xs
    rw [show 2*(xs.length+1)=2+2*xs.length by omega,pow_add]
    apply mul_le_mul
    · nlinarith [sq_nonneg κ]
    · exact ih ht
    · positivity
    · positivity

lemma wordCost_log (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) :
    log (wordCost κ xs)=(xs.length:ℝ)*(2*log κ)+
      (xs.map (fun p=>log |p.1*p.2|)).sum := by
  induction xs with
  | nil => simp [wordCost]
  | cons p xs ih =>
    have hp:=hxs p (by simp)
    have ht : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2| := fun p hp => hxs p (by simp [hp])
    have hn : |p.1*p.2|≠0 := by
      rw [abs_mul]
      exact ne_of_gt (mul_pos (by linarith [hp.1]) (by linarith [hp.2]))
    have hc : 0<wordCost κ xs := lt_of_lt_of_le (by positivity) (wordCost_lower κ xs hκ ht)
    change log (κ^2*|p.1*p.2| *wordCost κ xs)=_
    rw [log_mul (mul_ne_zero (pow_ne_zero _ (by linarith : κ≠0)) hn) (ne_of_gt hc),
      log_mul (pow_ne_zero _ (by linarith : κ≠0)) hn,log_pow,ih ht]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    ring

lemma wordRatio_fixedPoint (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) :
    ∃ r∈Icc (-κ⁻¹) κ⁻¹,wordRatio κ xs r=r := by
  have hi : 0<κ⁻¹ := inv_pos.mpr (by linarith)
  have hab : -κ⁻¹≤κ⁻¹ := by linarith
  have hc : ContinuousOn (fun r=>wordRatio κ xs r-r) (Icc (-κ⁻¹) κ⁻¹) :=
    (wordRatio_continuousOn κ xs hκ hxs).sub continuousOn_id
  have hl:=wordRatio_mem κ xs hκ hxs (-κ⁻¹) ⟨le_rfl,hab⟩
  have hu:=wordRatio_mem κ xs hκ hxs κ⁻¹ ⟨hab,le_rfl⟩
  have hz : (0:ℝ)∈Icc (wordRatio κ xs κ⁻¹-κ⁻¹)
      (wordRatio κ xs (-κ⁻¹)-(-κ⁻¹)) := by constructor <;> linarith [hl.1,hu.2]
  obtain ⟨r,hr,heq⟩:=intermediate_value_Icc' hab hc hz
  exact ⟨r,hr,by linarith⟩

/-- An actual SL eigenvector identifies the actual Poincare displacement
infimum. No assigned trace length is substituted for translation length. -/
lemma actual_eigenvalue_translation_length (A : SL(2,ℝ)) (ρ r : ℝ)
    (hv : A.val.mulVec ![1,r]=ρ • ![1,r]) (hρ : 1< |ρ|) :
    hyperbolicTranslationLength A=2*log |ρ| := by
  have h0:=congrFun hv 0
  have h1:=congrFun hv 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.smul_apply,smul_eq_mul,mul_one] at h0 h1
  have hd:=A.property
  rw [Matrix.det_fin_two] at hd
  have he : ρ^2-(A.val 0 0+A.val 1 1)*ρ+1=0 := by
    linear_combination -ρ*h0+A.val 1 1*h0-A.val 0 1*h1-hd
  have hn : ρ≠0 := by intro hz; norm_num [hz] at hρ
  have ht : Matrix.trace A.val=ρ+ρ⁻¹ := by
    rw [Matrix.trace_fin_two]
    field_simp
    nlinarith [he]
  have ha : |Matrix.trace A.val|=|ρ|+|ρ|⁻¹ := by
    rw [ht]
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · rw [abs_of_neg hneg,abs_of_neg (add_neg hneg (inv_lt_zero.mpr hneg)),inv_neg]
      ring
    · rw [abs_of_pos hpos,abs_of_pos (add_pos hpos (inv_pos.mpr hpos))]
  have hp : 0< |ρ| := by linarith
  have hi : 0< |ρ|⁻¹ := inv_pos.mpr hp
  have hh : 2 < |Matrix.trace A.val| := by
    rw [ha]
    have hmul:=mul_pos (sub_pos.mpr hρ) (sub_pos.mpr hρ)
    have hinv : |ρ| *|ρ|⁻¹=1 := mul_inv_cancel₀ (ne_of_gt hp)
    by_contra! hle
    have hz:=mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (sub_nonpos.mpr hle)
    nlinarith
  have hc : cosh (log |ρ|)=(|ρ|+|ρ|⁻¹)/2 := by
    rw [cosh_eq,exp_log hp,exp_neg,exp_log hp]
  unfold hyperbolicTranslationLength
  rw [translationLength_eq_arcosh A hh,ha,←hc,
    arcosh_cosh (le_of_lt (log_pos hρ))]

lemma word_translation_lower_bound (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) (hne : xs≠[]) :
    4*(xs.length:ℝ)*log κ+2*(xs.map (fun p=>log |p.1*p.2|)).sum≤
      hyperbolicTranslationLength (wordMatrix κ xs) := by
  obtain ⟨r,hr,hfix⟩:=wordRatio_fixedPoint κ xs hκ hxs
  have hb:=wordFactor_bound κ xs hκ hxs r hr
  have hp : 0<κ^(2*xs.length) := by positivity
  have hc:=wordCost_lower κ xs hκ hxs
  have hcost : 0<wordCost κ xs := lt_of_lt_of_le hp hc
  have hg : 1< |wordFactor κ xs r| := by
    have hl : 0<2*xs.length := Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hne)
    exact lt_of_lt_of_le (one_lt_pow₀ hκ (by omega : 2*xs.length≠0)) (le_trans hc hb)
  have hv:=wordMatrix_mulVec κ xs hκ hxs r hr
  rw [hfix] at hv
  rw [actual_eigenvalue_translation_length _ _ r hv hg]
  have hlog:=log_le_log hcost hb
  rw [wordCost_log κ xs hκ hxs] at hlog
  linarith

end WP.V5.Spectral.FunnelWordProof
