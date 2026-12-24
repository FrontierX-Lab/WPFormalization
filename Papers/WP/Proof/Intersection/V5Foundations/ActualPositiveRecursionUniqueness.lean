import Papers.WP.Proof.Intersection.V5Foundations.ActualPositiveRecursionLocality
/-! Signed-array uniqueness by actual stable complexity. No top-degree
array values beyond the three original complexity-one bases are assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsRecursionProof
open Set
open WP.V5.Task2.Foundations

lemma signed_arrays_unique (Y : ℝ) (U V : ℕ → List ℤ → ℝ)
    (hzeroU : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → U g ds = 0)
    (hzeroV : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → V g ds = 0)
    (hb₀ : U 0 [0,0,0] = V 0 [0,0,0])
    (hb₁ : U 1 [1] = V 1 [1]) (hb₂ : U 1 [0] = V 1 [0])
    (hrecU : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      U g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS U g pivot d Y)
    (hrecV : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      V g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS V g pivot d Y) :
    ∀ g ds, 1 ≤ ds.length → U g ds = V g ds := by
  have aux (h : ℕ) : ∀ g ds, 1 ≤ ds.length → complexity g ds.length=h → U g ds = V g ds := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g ds hn he
      by_cases hs : Stable g ds.length
      · by_cases hpos : ∀ k ∈ ds, 0 ≤ k
        · by_cases hex : 3*(g:ℤ)-3+ds.length < ds.sum
          · rw [hzeroU _ _ (Or.inr (Or.inr hex)),hzeroV _ _ (Or.inr (Or.inr hex))]
          · let d := ds.map Int.toNat
            have hlen : d.length=ds.length := List.length_map _
            have hmap : d.map Int.ofNat=ds := map_ofNat_toNat ds hpos
            have hsum : (d.sum:ℤ)=ds.sum := by rw [←sum_map_int,hmap]
            have hd : d.sum ≤ dimension g d.length := by
              rw [hlen]
              have hdim := dimension_cast_of_stable g ds.length hs
              have hz : (d.sum:ℤ) ≤ (dimension g ds.length:ℤ) := by rw [hsum,hdim];omega
              exact_mod_cast hz
            by_cases hsmall : h ≤ 1
            · have hg : g=0 ∨ g=1 := by unfold Stable at hs;unfold complexity at he;omega
              rcases hg with rfl|rfl
              · have hlen0 : d.length=3 := by unfold Stable at hs;unfold complexity at he;omega
                have hsum0 : d.sum=0 := by rw [hlen0] at hd;norm_num [dimension] at hd;omega
                have hzeros := List.sum_eq_zero_iff_forall_eq_nat.mp hsum0
                have hd0 : d=List.replicate 3 0 := List.eq_replicate_iff.mpr ⟨hlen0,hzeros⟩
                have hc0 : ds=[0,0,0] := by rw [←hmap,hd0];rfl
                rw [hc0]
                exact hb₀
              · have hlen1 : d.length=1 := by unfold Stable at hs;unfold complexity at he;omega
                obtain ⟨q,hdq⟩ := List.length_eq_one_iff.mp hlen1
                have hq : q ≤ 1 := by rw [hdq] at hd;simpa only [List.sum_cons,List.sum_nil,add_zero,dimension,List.length_cons,List.length_nil] using hd
                have hcs : ds=[(q:ℤ)] := by rw [←hmap,hdq];rfl
                rw [hcs]
                by_cases hq0 : q=0
                · subst q
                  exact hb₂
                · have hq1 : q=1 := by omega
                  subst q
                  exact hb₁
            · have hh : 2 ≤ h := by omega
              cases hdq : d with
              | nil => simp only [hdq,List.length_nil] at hlen;omega
              | cons pivot tail =>
                have hl : tail.length+1=ds.length := by simpa only [hdq,List.length_cons] using hlen
                have hparent : ((pivot:ℤ)::tail.map Int.ofNat)=ds := by
                  simpa only [hdq,List.map_cons,Int.ofNat_eq_natCast] using hmap
                have hhe : complexity g (tail.length+1)=h := by rw [hl];exact he
                have hhd : (pivot::tail).sum ≤ dimension g (tail.length+1) := by
                  simpa only [hdq,List.length_cons] using hd
                rw [←hparent,hrecU _ _ _ (by omega) hhd,hrecV _ _ _ (by omega) hhd]
                exact candidate_rhs_eq_of_lower Y U V hzeroU hzeroV g pivot h tail hh hhe
                  (fun g' cs hne hlt => ih (complexity g' cs.length) hlt g' cs hne rfl)
        · have hneg : ∃ k ∈ ds,k<0 := by
            push Not at hpos
            obtain ⟨k,hk,hlt⟩ := hpos
            exact ⟨k,hk,by omega⟩
          rw [hzeroU _ _ (Or.inr (Or.inl hneg)),hzeroV _ _ (Or.inr (Or.inl hneg))]
      · rw [hzeroU _ _ (Or.inl hs),hzeroV _ _ (Or.inl hs)]
  exact fun g ds hn => aux (complexity g ds.length) g ds hn rfl

end WP.V5.FoundationsRecursionProof
