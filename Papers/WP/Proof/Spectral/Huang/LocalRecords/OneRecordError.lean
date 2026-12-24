import Papers.WP.Proof.Spectral.Huang.LocalRecords.RecordLocalExpansion
import Papers.WP.Proof.Spectral.Huang.LocalRecords.RecordPrefactorBound

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

/-- Actual finite giant-ratio residual, with source-canonical local limits. -/
def recordRatioError {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (r:RetainedRecord p h a R) (g n:ℕ) (x:Fin k→ℝ) : ℝ :=
  let δ := r.val.deficit h a
  largeVolume G r g n x/cuspVolume G g n-
    ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
      (∑j∈range (R-δ+1),localShiftedCoefficient G n (r.val.shift h) δ (n-r.val.outside a)
        r.val.star.val.card (blockLengths r.val.star x) j/(g:ℝ)^j)

lemma recordPrefactor_nonneg {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (r:RetainedRecord p h a R) (n:ℕ) (x:Fin k→ℝ) :
    0 ≤ recordPrefactor G r n x := by
  unfold recordPrefactor smallVolume wpVolume
  positivity

/-- One complete actual retained-record error. The sharp cusp degree counts the actual labels and the local order. -/
theorem one_record_error_sharp (P:PsiTheory) (G:WeilPeterssonGeometry.{u,v} P) :
    ∃ U:ℝ,1 ≤ U ∧ ∃ c C:ℕ,2 ≤ c ∧ 8 ≤ C ∧
      ∀{k:ℕ}(p:CarrierPattern k)(h a R n g:ℕ)(T:ℝ)(r:RetainedRecord p h a R),
      3 ≤ 2*h+a+k → r.val.outside a ≤ n →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      let δ := r.val.deficit h a
      let L := R-δ+r.val.shift h+δ+1
      let Λ := ∑i,x i
      |p.jacobian x*recordPrefactor G r n x*recordRatioError G r g n x| ≤
        (n+1:ℝ)^(r.val.outside a+(R-δ)+1)/(g:ℝ)^(R+1)*
          ((U*(4*Real.pi^2))^δ*(δ.factorial:ℝ))*
          (((c*L:ℕ):ℝ)^(c*(R-δ+1)))*(1+Λ)^(k+2*(R-δ)+2)*exp Λ := by
  obtain ⟨U,hU,hpref⟩ := actual_record_prefactor_bound_sharp P G
  obtain ⟨c,C,hc,hC,hloc⟩ := record_local_expansion G
  refine ⟨U,hU,c,C,hc,hC,?_⟩
  intro k p h a R n g T r hst hn hdom x hx
  let δ := r.val.deficit h a
  let Λ := ∑i,x i
  let X := ∑i∈r.val.star.val,x i
  let L := R-δ+r.val.shift h+δ+1
  let A := (U*(4*Real.pi^2))^δ*(δ.factorial:ℝ)
  let B := ((c*L:ℕ):ℝ)^(c*(R-δ+1))
  have hδ : δ ≤ R := r.property.2.2.2
  have hΛ : 0 ≤ Λ := sum_nonneg (fun i hi=>hx i)
  have hX : 0 ≤ X := sum_nonneg (fun i hi=>hx i)
  have hXΛ : X ≤ Λ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn=>hx i)
  have hgp : (0:ℝ)<g := by
    have hg := unabsorbed_reconstruction_genus C R n g T hC hdom
    exact_mod_cast (show 0<g by omega)
  have hp0 := recordPrefactor_nonneg G r n x
  have hj0 := p.jacobian_nonneg x hx
  have hj := p.jacobian_upper x hx
  have hp : recordPrefactor G r n x ≤ (n+1:ℝ)^(r.val.outside a)*A*exp (Λ-X/2) := hpref p h a R n r hst x hx
  have he := hloc p h a R n g T r hst hn hdom x hx
  dsimp only at he
  rw [show (∑i,blockLengths r.val.star x i)=X from sum_enumerated_slots r.val.star.val x] at he
  change |recordRatioError G r g n x| ≤
    (1/(g:ℝ)^(R+1))*(n+1:ℝ)^(R-δ+1)*B*(1+X)^(2*(R-δ)+2)*exp (X/2) at he
  have he' : |recordRatioError G r g n x| ≤
      (1/(g:ℝ)^(R+1))*(n+1:ℝ)^(R-δ+1)*B*(1+Λ)^(2*(R-δ)+2)*exp (X/2) := by
    apply he.trans
    have hb : 0 ≤ B := by dsimp [B];positivity
    gcongr
  have hmul := mul_le_mul (mul_le_mul hj hp hp0 (by positivity)) he' (abs_nonneg _) (by positivity)
  rw [abs_mul,abs_mul,abs_of_nonneg hj0,abs_of_nonneg hp0]
  apply hmul.trans_eq
  have hs : (n+1:ℝ)^(r.val.outside a)*(n+1:ℝ)^(R-δ+1)=(n+1:ℝ)^(r.val.outside a+(R-δ)+1) := by
    rw [←pow_add,add_assoc]
  have hl : (1+Λ)^k*(1+Λ)^(2*(R-δ)+2)=(1+Λ)^(k+2*(R-δ)+2) := by
    rw [←pow_add]
    congr 1
  have hex : exp (Λ-X/2)*exp (X/2)=exp Λ := by rw [←exp_add];congr 1;ring
  calc
    _ = ((n+1:ℝ)^(r.val.outside a)*(n+1:ℝ)^(R-δ+1))/(g:ℝ)^(R+1)*A*B*
        ((1+Λ)^k*(1+Λ)^(2*(R-δ)+2))*(exp (Λ-X/2)*exp (X/2)) := by ring
    _ = _ := by rw [hs,hl,hex]

/-- One complete actual retained-record error. The sharp cusp degree counts the actual labels and the local order. -/
theorem one_record_error (P:PsiTheory) (G:WeilPeterssonGeometry.{u,v} P) :
    ∃ U:ℝ,1 ≤ U ∧ ∃ c C:ℕ,2 ≤ c ∧ 8 ≤ C ∧
      ∀{k:ℕ}(p:CarrierPattern k)(h a R n g:ℕ)(T:ℝ)(r:RetainedRecord p h a R),
      3 ≤ 2*h+a+k → r.val.outside a ≤ n →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      let δ := r.val.deficit h a
      let L := R-δ+r.val.shift h+δ+1
      let Λ := ∑i,x i
      |p.jacobian x*recordPrefactor G r n x*recordRatioError G r g n x| ≤
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*
          ((U*(4*Real.pi^2))^δ*(δ.factorial:ℝ))*
          (((c*L:ℕ):ℝ)^(c*(R-δ+1)))*(1+Λ)^(k+2*(R-δ)+2)*exp Λ := by
  obtain ⟨U,hU,c,C,hc,hC,h⟩ := one_record_error_sharp P G
  refine ⟨U,hU,c,C,hc,hC,?_⟩
  intro k p h₀ a R n g T r hst hn hdom x hx δ L Λ
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hΛ : 0 ≤ Λ := sum_nonneg fun i _ => hx i
  have hA : r.val.outside a+(R-δ)+1 ≤ R+2 := by
    have h₁ := record_shift_outside_budget r hst
    have h₂ := r.property.2.2.2
    dsimp only [δ]
    omega
  exact (h p h₀ a R n g T r hst hn hdom x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hA) (by positivity))
        (by positivity)) (by positivity)) (by positivity)) (by positivity))

end WP.V5.Spectral.RetainedProof
