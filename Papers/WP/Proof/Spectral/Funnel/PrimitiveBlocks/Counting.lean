import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.FinCode
import Papers.WP.Proof.Spectral.Funnel.WordTail.WordSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.FunnelWordTail WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real

/-- The empty word is EXCLUDED. All nonempty cyclic block counts and all
integer powers/signs remain, including proper powers and rotations. -/
def totalCodeWeight (z s:ℝ) (c:CyclicCodes) : ℝ :=
  if 1≤c.1 then blockWordWeight z s c.1 c.2 else 0

lemma total_code_weight_nonneg (z s:ℝ) (c:CyclicCodes) : 0≤totalCodeWeight z s c := by
  unfold totalCodeWeight
  split_ifs
  · exact block_word_weight_nonneg z s c.1 c.2
  · exact le_rfl

lemma geometric_positive_part {r:ℝ} (hr:0≤r) (hr1:r<1) :
    Summable (fun q:ℕ=>if q=0 then (0:ℝ) else r^q) ∧
      (∑'q:ℕ,if q=0 then (0:ℝ) else r^q)=r/(1-r) := by
  have hnorm:‖r‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).summable
  have hnonneg (q:ℕ):0≤(if q=0 then (0:ℝ) else r^q) := by
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hr q
  have hle (q:ℕ):(if q=0 then (0:ℝ) else r^q)≤r^q := by
    split_ifs
    · exact pow_nonneg hr q
    · exact le_rfl
  have hv := hg.of_nonneg_of_le hnonneg hle
  refine ⟨hv,?_⟩
  calc
    _ = ∑'q:ℕ,r^(q+1) := by
      simpa only [ite_true,Nat.add_one_ne_zero,ite_false,zero_add] using hv.tsum_eq_zero_add
    _ = (∑'q:ℕ,r^q)*r := by
      simp only [pow_succ]
      exact hg.tsum_mul_right r
    _ = r/(1-r) := by rw [tsum_geometric_of_norm_lt_one hnorm];ring

/-- ALL actual finite matrix codes are summable when the explicit scalar
ratio is below1. This is derived from the true integer-word bound. -/
theorem total_code_mass {z s:ℝ} (hz:1/2 < z) (hs:0 < s)
    (hr:wordRatio z s<1) :
    Summable (totalCodeWeight z s) ∧
      (∑'c:CyclicCodes,totalCodeWeight z s c)≤wordRatio z s/(1-wordRatio z s) := by
  have hr0:0≤wordRatio z s := by
    exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hv := geometric_positive_part hr0 hr
  have hi (q:ℕ):Summable (fun p:BlockCode q=>totalCodeWeight z s ⟨q,p⟩) := by
    by_cases hq:1≤q
    · simpa only [totalCodeWeight,hq,ite_true] using (actual_block_word_mass hz hs q hq).1
    · simpa only [totalCodeWeight,hq,ite_false] using (summable_zero : Summable (fun _:BlockCode q=>(0:ℝ)))
  have hb (q:ℕ):(∑'p:BlockCode q,totalCodeWeight z s ⟨q,p⟩)≤
      (if q=0 then (0:ℝ) else (wordRatio z s)^q) := by
    by_cases hq:q=0
    · subst q
      simp only [totalCodeWeight,show ¬(1≤0) by omega,ite_false,tsum_zero,ite_true,le_refl]
    · have hq1:1≤q := by omega
      simpa only [totalCodeWeight,hq1,hq,ite_true,ite_false] using (actual_block_word_mass hz hs q hq1).2
  have ho := hv.1.of_nonneg_of_le (fun q=>tsum_nonneg (fun p=>total_code_weight_nonneg z s ⟨q,p⟩)) hb
  have hall := (summable_sigma_of_nonneg (total_code_weight_nonneg z s)).mpr ⟨hi,ho⟩
  refine ⟨hall,?_⟩
  rw [hall.tsum_sigma' hi]
  exact (ho.tsum_le_tsum hb hv.1).trans_eq hv.2

lemma total_code_weight_primitive (z:ℝ) (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    totalCodeWeight z s.val (primitiveSigmaCode s a)=exp (-z*Classes.length (actualFunnelGroup s) a) := by
  have hp := primitive_sigma_code_spec s a
  have ha:admissibleBlockCode (primitiveSigmaCode s a).2 := ⟨hp.2.1,hp.2.2⟩
  simp only [totalCodeWeight,hp.1,ite_true,blockWordWeight,ha]
  rw [←primitive_sigma_code_length]

/-- The ORIGINAL primitive-class sum, with no abstract length sequence or
count/summability input. The actual section into ALL codes is injective. -/
theorem actual_primitive_exponential_mass {z:ℝ} (hz:1/2 < z) (s:Waist)
    (hr:wordRatio z s.val<1) :
    Summable (fun a:Classes.Primitive (actualFunnelGroup s)=>exp (-z*Classes.length (actualFunnelGroup s) a)) ∧
      (∑'a:Classes.Primitive (actualFunnelGroup s),exp (-z*Classes.length (actualFunnelGroup s) a))≤
        wordRatio z s.val/(1-wordRatio z s.val) := by
  have hmass := total_code_mass hz s.property hr
  have hinj := primitive_sigma_code_injective s
  have hsum := hmass.1.comp_injective hinj
  have heq:(fun a:Classes.Primitive (actualFunnelGroup s)=>totalCodeWeight z s.val (primitiveSigmaCode s a))=
      (fun a=>exp (-z*Classes.length (actualFunnelGroup s) a)) := by
    funext a
    exact total_code_weight_primitive z s a
  change Summable (fun a:Classes.Primitive (actualFunnelGroup s)=>totalCodeWeight z s.val (primitiveSigmaCode s a)) at hsum
  rw [heq] at hsum
  refine ⟨hsum,?_⟩
  have hbound := tsum_comp_le_tsum_of_inj hmass.1 (total_code_weight_nonneg z s.val) hinj
  change (∑'a:Classes.Primitive (actualFunnelGroup s),totalCodeWeight z s.val (primitiveSigmaCode s a))≤_ at hbound
  rw [heq] at hbound
  exact hbound.trans hmass.2

end WP.V5.Spectral.PrimitiveBlocks
