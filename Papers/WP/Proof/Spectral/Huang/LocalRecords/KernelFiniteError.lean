import Papers.WP.Proof.Spectral.Huang.LocalRecords.RetainedKernelExpansion

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

/-- Fully explicit one-record budget, with no geometric/statistical property
as a field. It is proved from actual volumes and local4.2 in one_record_error. -/
def oneRecordBudget (U:ℝ) (c:ℕ) {k:ℕ} {p:CarrierPattern k} {h a R:ℕ}
    (r:RetainedRecord p h a R) (g n:ℕ) (x:Fin k→ℝ) : ℝ :=
  let δ := r.val.deficit h a
  let L := R-δ+r.val.shift h+δ+1
  let Λ := ∑i,x i
  (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((U*(4*Real.pi^2))^δ*(δ.factorial:ℝ))*
    (((c*L:ℕ):ℝ)^(c*(R-δ+1)))*(1+Λ)^(k+2*(R-δ)+2)*exp Λ

/-- Actual finite kernel bound on the weaker unabsorbed domain. Every record
error is estimated, and the actual positive tail remains explicit. Only the
uniform scalar compression and later integrations remain outside this theorem. -/
theorem actual_kernel_finite_error (P:PsiTheory) (G:WeilPeterssonGeometry.{u,v} P) :
    ∃ U:ℝ,1 ≤ U ∧ ∃ c C:ℕ,2 ≤ c ∧ 8 ≤ C ∧
      ∀{k:ℕ}(p:CarrierPattern k)(g n h a R:ℕ)(T:ℝ),
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      3 ≤ 2*h+a+k → 2*R<ambientFactorialIndex g n →
      ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      |actualCarrierKernel G p g n h a x-
        ∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j| ≤
        patternBoundaryTail G p g n h a R x+
          ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},oneRecordBudget U c r.val g n x := by
  obtain ⟨U,hU,c,C,hc,hC,hrec⟩ := one_record_error P G
  refine ⟨U,hU,c,C,hc,hC,?_⟩
  intro k p g n h a R T hdom hst hN x hx
  apply (actual_kernel_abs_error G p g n h a R C T hC hdom hst hN x hx).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro r hr
  exact hrec p h a R n g T r.val hst r.property hdom x hx

end WP.V5.Spectral.RetainedProof
