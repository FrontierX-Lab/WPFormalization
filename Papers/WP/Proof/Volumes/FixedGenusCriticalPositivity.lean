import Papers.WP.Proof.Intersection.Finite
import Papers.WP.Proof.Intersection.PrimitiveLower

/-! Strict positivity of the actual all-degree-two critical term using only
DVV lower bounds, string, dilaton and the two original initial values.
No one-point formula, upper bound or KdV root is used. -/
noncomputable section
namespace WP.FixedGenus
lemma zeros_twos_step (P : PsiTheory) (g p m : ℕ) (hstable : Stable g (p+m)) :
    P.psi g (List.replicate (p+1) 0 ++ List.replicate (m+1) 2) =
      (m+1 : ℝ) * (2*(g : ℝ)-2+p+m) *
        P.psi g (List.replicate p 0 ++ List.replicate m 2) := by
  have hstbase : 2 < 2*g+p+m := by simpa [Stable,Nat.add_assoc] using hstable
  let d : List ℤ := List.replicate p 0 ++ List.replicate (m+1) 2
  have hdlen : d.length = p + (m+1) := by simp [d]
  have hst : Stable g d.length := by simp only [Stable]; omega
  have hs := P.string g d hst
  have hleft : 0 :: d = List.replicate (p+1) 0 ++ List.replicate (m+1) 2 := by
    simp [d, List.replicate_succ]
  rw [hleft, hdlen, Finset.sum_range_add] at hs
  have hz : ∑ j ∈ Finset.range p, P.psi g (d.set j (d[j]!-1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hget : d[j]! = 0 := by
      apply List.getElem!_of_getElem?
      change (List.replicate p (0 : ℤ) ++ List.replicate (m+1) 2)[j]? = some 0
      rw [List.getElem?_append_left (by simpa using hjp)]
      simp [hjp]
    rw [hget]
    norm_num
    exact psi_set_negative P g d j (by omega)
  rw [hz, zero_add] at hs
  have hmterm : ∀ j ∈ Finset.range (m+1),
      P.psi g (d.set (p+j) (d[p+j]!-1)) =
        (2*(g : ℝ)-2+p+m) * P.psi g (List.replicate p 0 ++ List.replicate m 2) := by
    intro j hj
    have hjm : j < m+1 := Finset.mem_range.mp hj
    have hidx : p+j < d.length := by omega
    have hget : d[p+j]! = 2 := by
      apply List.getElem!_of_getElem?
      change (List.replicate p (0 : ℤ) ++ List.replicate (m+1) 2)[p+j]? = some 2
      rw [List.getElem?_append_right (by simp)]
      simp [hjm]
    have herase : d.eraseIdx (p+j) = List.replicate p 0 ++ List.replicate m 2 := by
      rw [List.eraseIdx_append_of_length_le (by simp)]
      simp [List.eraseIdx_replicate, hjm]
    have hp := List.set_perm_cons_eraseIdx hidx (1 : ℤ)
    rw [hget]
    norm_num
    rw [P.symmetry g _ _ hp, herase, P.dilaton]
    · simp only [List.length_append, List.length_replicate, Nat.cast_add]
      ring
    · simp only [Stable, List.length_append, List.length_replicate]
      omega
  rw [Finset.sum_congr rfl hmterm] at hs
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using hs


lemma unmarked_twos_pos (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    0 < P.psi g (List.replicate (3*g-3) 2) := by
  let d : List ℕ := List.replicate (3*g-3) 2
  have hdlen : d.length = 3*g-3 := by simp [d]
  have hdim : d.sum = dimension g d.length := by
    simp only [d,List.sum_replicate,List.length_replicate,nsmul_eq_mul,Nat.cast_id,dimension]
    omega
  have h := pureC_primitive_lower P g d (by omega) (by rw [hdlen];omega)
    (by intro k hk;have := List.mem_replicate.mp hk;omega) hdim
  have hp : 0 < pureC P g d := lt_of_lt_of_le (by norm_num) h
  unfold pureC at hp
  have hf : 0 ≤ (4:ℝ)^g*(d.map (fun k => (oddFactorial k:ℝ))).prod /
      (3^(complexity g d.length)*Real.Gamma (complexity g d.length)) := by
    apply div_nonneg
    · apply mul_nonneg (by positivity)
      apply List.prod_nonneg
      intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      positivity
    · exact mul_nonneg (by positivity) (gamma_nat_nonneg _)
  have hpsi : 0 < pure P g d := pos_of_mul_pos_right hp hf
  simpa [pure,d] using hpsi

lemma critical_psi_pos (P : PsiTheory) (g p : ℕ) (hs : Stable g p) :
    0 < P.psi g (List.replicate p 0 ++ List.replicate (dimension g p) 2) := by
  induction p with
  | zero =>
    have hg : 2 ≤ g := by unfold Stable at hs;omega
    simpa [dimension] using unmarked_twos_pos P g hg
  | succ p ih =>
    by_cases hprev : Stable g p
    · have hp := ih hprev
      have hd : dimension g (p+1) = dimension g p+1 := by
        unfold dimension Stable at *
        omega
      have ht : Stable g (p+dimension g p) := by
        unfold Stable at *
        omega
      rw [hd,zeros_twos_step P g p (dimension g p) ht]
      apply mul_pos
      · apply mul_pos (by positivity)
        have hb : (2:ℝ) < 2*(g:ℝ)+(p:ℝ)+(dimension g p:ℝ) := by
          exact_mod_cast (show 2 < 2*g+p+dimension g p by unfold Stable at ht;omega)
        linarith
      · exact hp
    · have hc : (g=0 ∧ p=2) ∨ (g=1 ∧ p=0) := by unfold Stable at *;omega
      rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · norm_num [dimension,List.replicate_succ,P.base₀]
      · norm_num [dimension,List.replicate_succ,psi_1_0_2]

end WP.FixedGenus
