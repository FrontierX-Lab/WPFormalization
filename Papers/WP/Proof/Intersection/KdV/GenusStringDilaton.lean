import Papers.WP.Proof.Intersection.KdV.GenusKdV.Basic

/-! String and dilaton for the actual genus-selected tau correlators.
Signed descendants and the exact stable-tail hypotheses are retained. -/
noncomputable section
namespace WP.Analysis.DifferentialPolynomials

lemma lowered_label_sum (d : List ℤ) (j : ℕ) (hj : j<d.length) :
    (d.set j (d[j]!-1)).sum=d.sum-1 := by
  rw [List.sum_set']
  simp [hj]
  omega

lemma lowered_label_has_negative (d : List ℤ) (j : ℕ) (hj : j<d.length)
    (hn : ∃k∈d, k<0) : ∃k∈d.set j (d[j]!-1), k<0 := by
  obtain ⟨k,hk,hneg⟩ := hn
  have hp := List.set_perm_cons_eraseIdx (l:=d) hj (d[j]!-1)
  have hk' : k=d[j]! ∨ k∈d.eraseIdx j := by
    simpa [hj] using (List.getElem_cons_eraseIdx_perm (l:=d) hj).mem_iff.mpr hk
  rcases hk' with rfl | hk'
  · exact ⟨d[j]!-1,hp.mem_iff.mpr (List.mem_cons_self),by omega⟩
  · exact ⟨k,hp.mem_iff.mpr (List.mem_cons_of_mem _ hk'),hneg⟩

theorem tauCorrelator_string_signed (d : List ℤ) :
    tauCorrelator (0::d)=
      (∑j∈Finset.range d.length, tauCorrelator (d.set j (d[j]!-1)))+
        (if d=[0,0] then 1 else 0) := by
  by_cases hn : ∀k∈d, 0≤k
  · rw [tauCorrelator_string d hn]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact tauCorrelator_perm (List.set_perm_cons_eraseIdx (Finset.mem_range.mp hj) _).symm
  · have hneg : ∃k∈d, k<0 := by push Not at hn;exact hn
    have hl : tauCorrelator (0::d)=0 := tauCorrelator_neg_label _ (by
      obtain ⟨k,hk,h⟩ := hneg
      exact ⟨k,List.mem_cons_of_mem _ hk,h⟩)
    have hd : d≠[0,0] := by intro he;subst d;norm_num at hneg
    rw [hl,ite_eq_right hd,add_zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    exact tauCorrelator_neg_label _ (lowered_label_has_negative d j (Finset.mem_range.mp hj) hneg)

theorem tauPsi_string (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length) :
    tauPsi g (0::d)=∑j∈Finset.range d.length, tauPsi g (d.set j (d[j]!-1)) := by
  by_cases hd : (0::d).sum=3*(g:ℤ)-3+(0::d).length
  · rw [tauPsi_eq_of_dimension g _ hd,tauCorrelator_string_signed]
    have hbase : d≠[0,0] := by
      intro he
      subst d
      norm_num [WP.Stable] at hs hd
      omega
    rw [ite_eq_right hbase,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    symm
    apply tauPsi_eq_of_dimension
    rw [lowered_label_sum d j (Finset.mem_range.mp hj),List.length_set]
    simp only [List.sum_cons,List.length_cons,zero_add,Nat.cast_add,Nat.cast_one] at hd
    omega
  · rw [tauPsi_vanish g _ (Or.inr (Or.inr hd))]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply tauPsi_vanish _ _ (Or.inr (Or.inr ?_))
    rw [lowered_label_sum d j (Finset.mem_range.mp hj),List.length_set]
    simp only [List.sum_cons,List.length_cons,zero_add,Nat.cast_add,Nat.cast_one] at hd
    omega

lemma sum_signed_labels (d : List ℤ) :
    (∑j∈Finset.range d.length, (d[j]!:ℝ))=(d.sum:ℝ) := by
  induction d with
  | nil => simp
  | cons a d ih =>
    simpa only [List.length_cons,Finset.sum_range_succ',List.getElem!_cons_zero,
      List.getElem!_cons_succ,List.sum_cons,Int.cast_add,ih] using add_comm (d.sum:ℝ) (a:ℝ)

lemma correlatorMerger_zero (d : List ℤ) (hn : ∀k∈d, 0≤k) :
    correlatorMerger 0 d=(2*(d.sum:ℝ)+d.length)*tauCorrelator d := by
  unfold correlatorMerger
  have he : (∑j∈Finset.range d.length,
      ((lenardScale (d[j]!.toNat+0+1):ℝ)/(lenardScale d[j]!.toNat:ℝ))*
        tauCorrelator (((d[j]!.toNat+0:ℕ):ℤ)::d.eraseIdx j)) =
      ∑j∈Finset.range d.length, (2*(d[j]!:ℝ)+1)*tauCorrelator d := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hdj : 0≤d[j]! := hn _ (by simp [hj'])
    have hnz : (lenardScale d[j]!.toNat:ℝ)≠0 := by
      exact_mod_cast (Nat.ne_of_gt (lenardScale_pos _))
    have hp : tauCorrelator ((d[j]!.toNat:ℤ)::d.eraseIdx j)=tauCorrelator d := by
      rw [Int.toNat_of_nonneg hdj]
      exact tauCorrelator_perm (by simpa [hj'] using List.getElem_cons_eraseIdx_perm (l:=d) hj')
    simp only [Nat.add_zero,lenardScale_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,hp]
    rw [mul_div_cancel_right₀ _ hnz]
    have hc : (d[j]!.toNat:ℝ)=(d[j]!:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdj
    rw [hc]
  rw [he,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,sum_signed_labels]
  simp

/-- Actual all-genus dilaton equation, with its unique one-point exception. -/
theorem tauCorrelator_dilaton_raw (d : List ℤ) :
    3*tauCorrelator (1::d)=(2*(d.sum:ℝ)+d.length)*tauCorrelator d+
      (if d=[] then 1/8 else 0) := by
  by_cases hn : ∀k∈d, 0≤k
  · have h := tauCorrelator_dvv 0 d hn
    simpa [correlatorHandle,correlatorSeparating,antiSum_zero,lenardScale,
      correlatorMerger_zero d hn] using h
  · have hneg : ∃k∈d, k<0 := by push Not at hn;exact hn
    have hd := tauCorrelator_neg_label d hneg
    have hl : tauCorrelator (1::d)=0 := tauCorrelator_neg_label _ (by
      obtain ⟨k,hk,h⟩ := hneg
      exact ⟨k,List.mem_cons_of_mem _ hk,h⟩)
    have hne : d≠[] := by intro he;subst d;simp at hneg
    simp [hd,hl,hne]

theorem tauPsi_dilaton (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length) :
    tauPsi g (1::d)=(2*(g:ℝ)-2+d.length)*tauPsi g d := by
  by_cases hd : d.sum=3*(g:ℤ)-3+d.length
  · have hd' : (1::d).sum=3*(g:ℤ)-3+(1::d).length := by
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    rw [tauPsi_eq_of_dimension g _ hd',tauPsi_eq_of_dimension g _ hd]
    have hne : d≠[] := by
      intro he
      subst d
      simp only [List.sum_nil,List.length_nil,Nat.cast_zero,add_zero,WP.Stable] at hd hs
      omega
    have h := tauCorrelator_dilaton_raw d
    rw [ite_eq_right hne,add_zero] at h
    have hdR : (d.sum:ℝ)=3*(g:ℝ)-3+d.length := by exact_mod_cast hd
    rw [hdR] at h
    nlinarith
  · have hd' : (1::d).sum≠3*(g:ℤ)-3+(1::d).length := by
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    rw [tauPsi_vanish g _ (Or.inr (Or.inr hd')),tauPsi_vanish g _ (Or.inr (Or.inr hd)),mul_zero]

end WP.Analysis.DifferentialPolynomials
