import Papers.WP.Proof.Spectral.Huang.LocalRecords.SmallComponents
import Papers.WP.Proof.Spectral.Huang.LocalRecords.FiniteSmallVolumes

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset

/-- Actual version of the retained small-volume prefactor estimate. The literal count of labels outside the giant gives its cusp power,
and the small factorial budget is preserved. There is no ambient-genus threshold or quadratic cusp condition. -/
theorem actual_record_prefactor_bound_sharp (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ U : ℝ,1 ≤ U ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n:ℕ)
      (r:RetainedRecord p h a R),3 ≤ 2*h+a+k → ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      recordPrefactor G r n x ≤ (n+1:ℝ)^(r.val.outside a)*
        ((U*(4*Real.pi^2))^(r.val.deficit h a)*((r.val.deficit h a).factorial:ℝ))*
          Real.exp ((∑i,x i)-(∑i∈r.val.star.val,x i)/2) := by
  obtain ⟨U,hU,hupper⟩ := stable_boundary_product_upper P G
  have hU0 : 0 ≤ U := by linarith
  have hβ : (1:ℝ) ≤ 4*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  refine ⟨U,hU,?_⟩
  intro k p h a R n r hst x hx
  let d := r.val.deficit h a
  let s := ∑i:SmallComponent r,(2*componentGenus r i+componentMarked r i-3)
  have hbudget := component_index_budget r hst
  have hcard := component_card r
  have hsd : s ≤ d := by dsimp [s,d];omega
  have hbd : Fintype.card (SmallComponent r) ≤ d := by dsimp [s,d] at *;omega
  have hUP := pow_le_pow_right₀ hU hbd
  have hβP := pow_le_pow_right₀ hβ hsd
  have hfac : (s.factorial:ℝ) ≤ (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hsd
  have hexp := Real.exp_le_exp.mpr (component_length_exponent r x hx)
  have hv := hupper (SmallComponent r) (componentGenus r) (componentMarked r)
    (component_stable r hst) (componentLengths r x) (component_lengths_nonneg r x hx)
  have hv' : (∏i:SmallComponent r,wpVolume G (componentGenus r i) (componentMarked r i) (componentLengths r x i)) ≤
      (U*(4*Real.pi^2))^d*(d.factorial:ℝ)*Real.exp ((∑i,x i)-(∑i∈r.val.star.val,x i)/2) := by
    calc
      _ ≤ U^(Fintype.card (SmallComponent r))*(4*Real.pi^2)^s*(s.factorial:ℝ)*
          Real.exp ((∑i:SmallComponent r,∑j,componentLengths r x i j)/2) := hv
      _ ≤ U^d*(4*Real.pi^2)^d*(d.factorial:ℝ)*
          Real.exp ((∑i,x i)-(∑i∈r.val.star.val,x i)/2) :=
        mul_le_mul (mul_le_mul (mul_le_mul hUP hβP (by positivity) (by positivity)) hfac
          (by positivity) (by positivity)) hexp (by positivity) (by positivity)
      _ = _ := by simp only [mul_pow,mul_assoc]
  have hl := record_label_bound_sharp r n
  have hvol0 : (0:ℝ) ≤ ∏i:SmallComponent r,
      wpVolume G (componentGenus r i) (componentMarked r i) (componentLengths r x i) := by
    apply prod_nonneg
    intro i hi
    unfold wpVolume
    positivity
  calc
    _ = ((n.descFactorial (r.val.outside a):ℝ)/((a.factorial:ℝ)*∏B:p.Block,((r.val.cusps B).factorial:ℝ)))*
        (∏i:SmallComponent r,wpVolume G (componentGenus r i) (componentMarked r i) (componentLengths r x i)) := by
      rw [component_volume_product]
      unfold recordPrefactor
      ring
    _ ≤ (n+1:ℝ)^(r.val.outside a)*((U*(4*Real.pi^2))^d*(d.factorial:ℝ)*
        Real.exp ((∑i,x i)-(∑i∈r.val.star.val,x i)/2)) :=
      mul_le_mul hl hv' hvol0 (by positivity)
    _ = _ := by ring

/-- Actual version of the retained small-volume prefactor estimate. The one
label factor contributes at most s^(delta+1), and TOTAL small factorial budget
is preserved. There is no ambient-genus threshold or quadratic cusp condition. -/
theorem actual_record_prefactor_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ U : ℝ,1 ≤ U ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n:ℕ)
      (r:RetainedRecord p h a R),3 ≤ 2*h+a+k → ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      recordPrefactor G r n x ≤ (n+1:ℝ)^(r.val.deficit h a+1)*
        ((U*(4*Real.pi^2))^(r.val.deficit h a)*((r.val.deficit h a).factorial:ℝ))*
          Real.exp ((∑i,x i)-(∑i∈r.val.star.val,x i)/2) := by
  obtain ⟨U,hU,h⟩ := actual_record_prefactor_bound_sharp P G
  refine ⟨U,hU,?_⟩
  intro k p h₀ a R n r hst x hx
  have hA : r.val.outside a ≤ r.val.deficit h₀ a+1 := by
    have := record_shift_outside_budget r hst
    omega
  exact (h p h₀ a R n r hst x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hA) (by positivity)) (by positivity))

end WP.V5.Spectral.RetainedProof
