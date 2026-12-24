import Papers.WP.Proof.Spectral.Huang.Nonsimple.PhysicalKernelMeasurability
import Papers.WP.Proof.Spectral.Huang.LocalRecords.RecordPrefactorBound

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset Real

def retainedRecordCoefficientTerm {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)(n j:ℕ)(x:Fin k→ℝ) : ℝ :=
  p.jacobian x*recordPrefactor G r n x*
    (if r.val.deficit h a ≤ j then ((8*Real.pi^2)^(r.val.deficit h a))⁻¹*
      localShiftedCoefficient G n (r.val.shift h) (r.val.deficit h a) (n-r.val.outside a)
        r.val.star.val.card (blockLengths r.val.star x) (j-r.val.deficit h a) else 0)

lemma record_prefactor_nonneg {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)(n:ℕ)(x:Fin k→ℝ) :
    0 ≤ recordPrefactor G r n x := by
  unfold recordPrefactor smallVolume wpVolume
  positivity

lemma block_length_sum_le {k:ℕ}{p:CarrierPattern k}(B:p.Block)(x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    (∑i,blockLengths B x i) ≤ ∑i,x i := by
  unfold blockLengths
  rw [sum_enumerated_slots]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hx i)

/-- Actual per-record coefficients have finite uniform physical-support bounds.
This lemma proves existence only; the later quantitative order constants remain
controlled by the separate uniform error theorem. -/
theorem actual_record_coefficient_bounded (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)(n j:ℕ)
    (hst:3 ≤ 2*h+a+k)(hn:r.val.outside a ≤ n)(T:ℝ)(hT:0 ≤ T) :
    ∃M:ℝ,0 ≤ M ∧ ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → (∑i,x i) ≤ 2*T →
      |retainedRecordCoefficientTerm G r n j x| ≤ M := by
  classical
  by_cases hd:r.val.deficit h a ≤ j
  · obtain ⟨U,hU,hpref⟩ := actual_record_prefactor_bound P G
    obtain ⟨c,hc,hlocal⟩ := local_shifted_volume_classical G
    let δ := r.val.deficit h a
    let J := j-δ
    let L := J+r.val.shift h+δ+1
    let VP:ℝ := (n+1:ℝ)^(δ+1)*((U*(4*Real.pi^2))^δ*(δ.factorial:ℝ))*exp (2*T)
    let VQ:ℝ := (n+1:ℝ)^J*((c*L:ℕ):ℝ)^(c*J)*(1+2*T)^(2*J)*exp T
    let VJ:ℝ := (1+2*T)^k
    let b:ℝ := ((8*Real.pi^2)^δ)⁻¹
    have hU0 : 0 ≤ U := by linarith
    have hb : 0 ≤ b := by dsimp [b];positivity
    have hVP : 0 ≤ VP := by dsimp [VP];positivity
    have hVQ : 0 ≤ VQ := by dsimp [VQ];positivity
    have hVJ : 0 ≤ VJ := by dsimp [VJ];positivity
    refine ⟨VJ*VP*(b*VQ),by positivity,?_⟩
    intro x hx hxT
    have hΛ : 0 ≤ ∑i,x i := sum_nonneg (fun i _=>hx i)
    have hX : 0 ≤ ∑i,blockLengths r.val.star x i := sum_nonneg (fun i _=>hx _)
    have hX' : 0 ≤ ∑i∈r.val.star.val,x i := sum_nonneg (fun i _=>hx i)
    have hXΛ := block_length_sum_le r.val.star x hx
    have hdim := record_shift_outside_identity r hst
    have hp := (record_marked_count r hst n hn).2
    have hδ := record_deficit_pos r hst
    have hdim' : n-r.val.outside a+r.val.star.val.card+δ=n+2*r.val.shift h := by dsimp [δ];omega
    have hQ := (hlocal J (r.val.shift h) δ n (n-r.val.outside a) r.val.star.val.card
      (blockLengths r.val.star x) hδ hp hdim' (fun i=>hx _)).2 J le_rfl
    have hQbound : |localShiftedCoefficient G n (r.val.shift h) δ (n-r.val.outside a)
        r.val.star.val.card (blockLengths r.val.star x) J| ≤ VQ := by
      apply hQ.trans
      dsimp [VQ,L]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith) _)
          (by positivity)
      · apply exp_le_exp.mpr
        linarith
      · exact (exp_pos _).le
      · positivity
    have hP := hpref p h a R n r hst x hx
    have hPbound : |recordPrefactor G r n x| ≤ VP := by
      rw [abs_of_nonneg (record_prefactor_nonneg G r n x)]
      apply hP.trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    have hJbound : |p.jacobian x| ≤ VJ := by
      rw [abs_of_nonneg (p.jacobian_nonneg x hx)]
      exact (p.jacobian_upper x hx).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
    unfold retainedRecordCoefficientTerm
    rw [ite_eq_left hd,abs_mul,abs_mul,abs_mul,abs_of_nonneg hb]
    exact mul_le_mul (mul_le_mul hJbound hPbound (abs_nonneg _) hVJ)
      (mul_le_mul_of_nonneg_left hQbound hb) (mul_nonneg hb (abs_nonneg _)) (mul_nonneg hVJ hVP)
  · refine ⟨0,le_rfl,?_⟩
    intro x hx hxT
    simp only [retainedRecordCoefficientTerm,ite_eq_right hd,mul_zero,abs_zero,le_refl]

end WP.V5.Spectral.RetainedProof
