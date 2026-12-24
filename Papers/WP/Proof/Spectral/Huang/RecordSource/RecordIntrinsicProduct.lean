import Papers.WP.Proof.Spectral.Huang.RecordSource.RecordSourceProduct
import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelUniform

noncomputable section
universe u v
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset Real

/-- Source records(c) grading and reconstruction, derived directly from the
actual record and the two factors, on the intrinsic t=R+m+1 linear domain.
No support condition m<=2T/pi and no critical probability regime occurs. -/
theorem source_record_intrinsic_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ,8≤C ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n g:ℕ)
      (r:RetainedRecord p h a R),3≤2*h+a+k → r.val.outside a≤n →
      let t := R+carrierComplexity h a k+1
      let δ := r.val.deficit h a
      let J := R-δ
      let H := r.val.shift h
      let L := J+H+δ+1
      ((C*t:ℕ):ℝ)^C*(n+1:ℝ)≤g →
      H≤t ∧ L=R+H+1 ∧ L≤2*t ∧
      (n+2*H-δ=n-r.val.outside a+r.val.star.val.card) ∧
      (r.val.star.val.card≤n-r.val.outside a+r.val.star.val.card) ∧
      1≤r.val.star.val.card ∧
      r.val.outside a+J+1≤R+2 ∧ k+2*J+2≤2*t ∧
      2*R<ambientFactorialIndex g n ∧ H<g ∧
      ∀x:Fin k→ℝ,(∀i,0≤x i) →
        |recordFullPrefactor G r n x*recordRatioError G r g n x|≤
          (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*
            ((C*(δ+1):ℕ):ℝ)^(C*(δ+1))*((C*L:ℕ):ℝ)^(C*(J+1))*
            (1+∑i,x i)^(2*t)*exp (∑i,x i) := by
  obtain ⟨C,hC,herror⟩ := source_record_error_product G
  refine ⟨C,hC,?_⟩
  intro k p h a R n g r hst hn
  dsimp only
  let t := R+carrierComplexity h a k+1
  let δ := r.val.deficit h a
  let J := R-δ
  let H := r.val.shift h
  let L := J+H+δ+1
  intro hdom
  have hδ : δ≤R := r.property.2.2.2
  have hmδ := record_complexity_le_deficit r hst
  have hout := record_shift_outside_budget r hst
  have hH := record_shift_le_order r hst
  have hmark := record_marked_count r hst n hn
  have hstar : 1≤r.val.star.val.card := (p.block_nonempty r.val.star).card_pos
  have hm : carrierComplexity h a k+2=2*h+a+k := by unfold carrierComplexity;omega
  have hJlen : k+2*J+2≤2*t := by dsimp [J,δ,t];omega
  have hA : r.val.outside a+J+1≤R+2 := by dsimp [J,δ] at *;omega
  have hd : ((C*huangOrder R (carrierComplexity h a k:ℝ):ℕ):ℝ)^C*(n+1:ℝ)≤g := by
    simpa only [huangOrder,Nat.ceil_natCast] using hdom
  have hg := unabsorbed_reconstruction_genus C R n g (carrierComplexity h a k:ℝ) hC hd
  refine ⟨by omega,by omega,by omega,hmark.1,by omega,hstar,hA,hJlen,
    by unfold ambientFactorialIndex;omega,by omega,?_⟩
  intro x hx
  have he := herror p h a R n g (carrierComplexity h a k:ℝ) r hst hn hd x hx
  apply he.trans
  have hs := pow_le_pow_right₀ (show (1:ℝ)≤n+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]) hA
  have hΛ : 0≤∑i,x i := sum_nonneg (fun i _=>hx i)
  have hl := pow_le_pow_right₀ (show (1:ℝ)≤1+∑i,x i by linarith) hJlen
  dsimp only [t,δ,J,H,L] at hs hl ⊢
  gcongr
end WP.V5.Spectral.RecordsProof
