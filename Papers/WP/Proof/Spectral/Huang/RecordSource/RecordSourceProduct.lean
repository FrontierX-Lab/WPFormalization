import Papers.WP.Proof.Spectral.Huang.RecordPrefactor.SourceRecordPrefactor
import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders

noncomputable section
universe u v
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset Real

/-- Direct product of the genuine local shifted-volume error and the exact
A_out prefactor. One constant precedes all records. This keeps the source
cusp degree until the separate Euler budget is applied; no aggregate kernel
conclusion is used to reverse-engineer an internal record estimate. -/
theorem source_record_error_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ,8≤C ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n g:ℕ)(T:ℝ)
      (r:RetainedRecord p h a R),3≤2*h+a+k → r.val.outside a≤n →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ)≤g → ∀x:Fin k→ℝ,(∀i,0≤x i) →
      let δ := r.val.deficit h a
      let J := R-δ
      let L := J+r.val.shift h+δ+1
      let Λ := ∑i,x i
      |recordFullPrefactor G r n x*recordRatioError G r g n x|≤
        (n+1:ℝ)^(r.val.outside a+J+1)/(g:ℝ)^(R+1)*
          ((C*(δ+1):ℕ):ℝ)^(C*(δ+1))*((C*L:ℕ):ℝ)^(C*(J+1))*
          (1+Λ)^(k+2*J+2)*exp Λ := by
  obtain ⟨B,hB,hpref⟩ := source_record_prefactor_bound P G
  obtain ⟨c,D,hc,hD,hloc⟩ := record_local_expansion G
  let C := max B (max c D)
  have hBC : B≤C := le_max_left _ _
  have hcC : c≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 8≤C := hD.trans hDC
  refine ⟨C,hC,?_⟩
  intro k p h a R n g T r hst hn hdom x hx
  let δ := r.val.deficit h a
  let J := R-δ
  let L := J+r.val.shift h+δ+1
  let Λ := ∑i,x i
  let X := ∑i∈r.val.star.val,x i
  let U := ((C*(δ+1):ℕ):ℝ)^(C*(δ+1))
  let V := ((C*L:ℕ):ℝ)^(C*(J+1))
  have hδ : δ≤R := r.property.2.2.2
  have hΛ : 0≤Λ := sum_nonneg (fun i _hi=>hx i)
  have hX : 0≤X := sum_nonneg (fun i _hi=>hx i)
  have hXΛ : X≤Λ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _hi _hn=>hx i)
  have hL : 1≤L := by dsimp [L];omega
  have hP := hpref p h a R n r hst x hx
  have hcost := full_cost_power_mono B C (δ+1) (by omega) (by omega) hBC
  have hp : |recordFullPrefactor G r n x|≤(n+1:ℝ)^(r.val.outside a)*U*(1+Λ)^k*exp (Λ-X/2) := by
    apply hP.trans
    dsimp [U,Λ,X,δ] at hcost ⊢
    gcongr
  have hdomD := weaker_domain_mono D C R n g T (by omega) hDC hdom
  have he := hloc p h a R n g T r hst hn hdomD x hx
  dsimp only at he
  rw [show (∑i,blockLengths r.val.star x i)=X from sum_enumerated_slots r.val.star.val x] at he
  change |recordRatioError G r g n x|≤(1/(g:ℝ)^(R+1))*(n+1:ℝ)^(J+1)*
    ((c*L:ℕ):ℝ)^(c*(J+1))*(1+X)^(2*J+2)*exp (X/2) at he
  have hlocalCost : ((c*L:ℕ):ℝ)^(c*(J+1))≤V := by
    dsimp [V]
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (constant_power_mono c C L (by omega) hL hcC) (J+1)
  have he' : |recordRatioError G r g n x|≤(1/(g:ℝ)^(R+1))*(n+1:ℝ)^(J+1)*V*
      (1+Λ)^(2*J+2)*exp (X/2) := by
    apply he.trans
    gcongr
  rw [abs_mul]
  apply (mul_le_mul hp he' (abs_nonneg _) (by positivity)).trans_eq
  have hs : (n+1:ℝ)^(r.val.outside a)*(n+1:ℝ)^(J+1)=(n+1:ℝ)^(r.val.outside a+J+1) := by
    rw [←pow_add]
    congr 1
  have hl : (1+Λ)^k*(1+Λ)^(2*J+2)=(1+Λ)^(k+2*J+2) := by
    rw [←pow_add]
    congr 1
  have hex : exp (Λ-X/2)*exp (X/2)=exp Λ := by
    rw [←exp_add]
    congr 1
    ring
  calc
    _ = ((n+1:ℝ)^(r.val.outside a)*(n+1:ℝ)^(J+1))/(g:ℝ)^(R+1)*U*V*
        ((1+Λ)^k*(1+Λ)^(2*J+2))*(exp (Λ-X/2)*exp (X/2)) := by ring
    _ = _ := by rw [hs,hl,hex]
end WP.V5.Spectral.RecordsProof
