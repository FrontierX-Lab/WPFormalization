import Papers.WP.Proof.Intersection.GeneralMarkedStringAll
import Papers.WP.Proof.Intersection.PrimitiveIdentities
/-! Actual normalized string/dilaton identities, with the exceptional
terminal C_1(1) retained separately, as in Appendix B. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPrimitiveProof

lemma odd_weight_lower_entry (d : List ℕ) (j : ℕ) (hj : j < d.length)
    (hk : 0 < d[j]!) :
    (d.map (fun k => (oddFactorial k:ℝ))).prod =
      (2*(d[j]!:ℝ)+1)*((d.set j (d[j]!-1)).map (fun k => (oddFactorial k:ℝ))).prod := by
  have h₁ := ((List.getElem_cons_eraseIdx_perm hj).map (fun k => (oddFactorial k:ℝ))).prod_eq
  have h₂ := ((List.set_perm_cons_eraseIdx hj (d[j]!-1)).map (fun k => (oddFactorial k:ℝ))).prod_eq
  simp only [List.map_cons,List.prod_cons] at h₁ h₂
  rw [h₂,←h₁]
  have he : d[j]! = (d[j]!-1)+1 := by omega
  have hc : ((d[j]!-1:ℕ):ℝ) = (d[j]!:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)];norm_num
  have hf : (oddFactorial d[j]!:ℝ) =
      (2*(d[j]!:ℝ)+1)*(oddFactorial (d[j]!-1):ℝ) := by
    conv_lhs => arg 1;rw [he]
    rw [oddFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hc]
    ring
  simpa [hj,mul_assoc] using congrArg (fun t : ℝ =>
    t*(d.eraseIdx j |>.map (fun k => (oddFactorial k:ℝ))).prod) hf

lemma pureC_string_all_stable (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) :
    pureC P g (0::d) = ∑ j ∈ Finset.range d.length,
      if 0 < d[j]! then
        (2*(d[j]!:ℝ)+1)/(3*((complexity g (d.length+1):ℝ)-1))*
          pureC P g (d.set j (d[j]!-1)) else 0 := by
  have hc : complexity g (d.length+1) = complexity g d.length+1 := by
    unfold complexity Stable at *;omega
  have hh : (0:ℝ) < complexity g d.length := by
    exact_mod_cast (show 0 < complexity g d.length by unfold complexity Stable at *;omega)
  have hG : Real.Gamma (complexity g d.length:ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hh).ne'
  unfold pureC
  rw [pure_external_string P g d hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hk
  · simp only [List.length_cons,List.length_set,List.map_cons,List.prod_cons]
    rw [show oddFactorial 0 = 1 from by decide,Nat.cast_one,one_mul,hc]
    rw [Nat.cast_add,Nat.cast_one,Real.Gamma_add_one hh.ne',pow_succ]
    rw [odd_weight_lower_entry d j (Finset.mem_range.mp hj) hk]
    field_simp [hh.ne',hG]
    ring
  · simp

theorem primitive_string_dilaton_proved (P : PsiTheory) :
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length →
      pureC P g (0::d) = ∑ j ∈ Finset.range d.length,
        if 0 < d[j]! then
          (2*(d[j]!:ℝ)+1)/(3*((complexity g (d.length+1):ℝ)-1))*
            pureC P g (d.set j (d[j]!-1)) else 0) ∧
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → pureC P g (1::d) = pureC P g d) ∧
    pureC P 1 [1] = 1/6 := by
  refine ⟨pureC_string_all_stable P,pureC_dilaton P,?_⟩
  exact pureC_genus_one_ones P 1 le_rfl

end WP.V5.FoundationsPrimitiveProof
