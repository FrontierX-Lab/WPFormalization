import Papers.WP.Proof.Weighted.V5Foundations.SeparatingEnvelope.ActualValidNodeSupremum
import Papers.WP.Proof.Weighted.PackProfile
/-! The literal source summand, its left/right involution, and its domination
by the already proved complete Gamma/label profile. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsSeparatingEnvelopeProof
open WP WP.V5.Task2.Foundations Set
open scoped BigOperators

def envelopeSplitTerm (c:ℝ) (g pivot:ℕ) (d:List ℕ) (iI:ℕ×Finset ℕ) : ℝ :=
  let n1 := iI.2.card+1
  let n2 := d.length-iI.2.card+1
  let h1 := complexity iI.1 n1
  let h2 := complexity (g-iI.1) n2
  if Stable iI.1 n1 ∧ Stable (g-iI.1) n2 then
    Real.Gamma h1*Real.Gamma h2/Real.Gamma (complexity g (d.length+1))*
      separatingNodeWeightSup c g pivot d iI.1 iI.2*Real.exp ((1/12:ℝ)*min h1 h2)
  else 0

lemma envelopeSplitTerm_nonneg (c:ℝ) (g pivot:ℕ) (d:List ℕ) (iI:ℕ×Finset ℕ) :
    0 ≤ envelopeSplitTerm c g pivot d iI := by
  unfold envelopeSplitTerm
  dsimp only
  split_ifs
  · apply mul_nonneg _ (Real.exp_nonneg _)
    apply mul_nonneg
    · exact div_nonneg (mul_nonneg (gamma_nat_nonneg _) (gamma_nat_nonneg _)) (gamma_nat_nonneg _)
    · rw [separatingNodeWeightSup_pair]
      exact pairWeightSup_nonneg _ _ _ _ _ _
  · exact le_rfl

lemma separatingNodeWeightSup_swap (c:ℝ) (g pivot:ℕ) (d:List ℕ) (i:ℕ) (hi:i ≤ g)
    (I:Finset ℕ) (hI:I⊆Finset.range d.length) :
    separatingNodeWeightSup c g pivot d (g-i) ((Finset.range d.length)\I)=
      separatingNodeWeightSup c g pivot d i I := by
  have hdouble : (Finset.range d.length)\((Finset.range d.length)\I)=I := by
    ext j
    simp only [Finset.mem_sdiff]
    constructor
    · intro hj
      by_contra hjI
      exact hj.2 ⟨hj.1,hjI⟩
    · intro hj
      exact ⟨hI hj,fun h => h.2 hj⟩
  rw [separatingNodeWeightSup_pair,separatingNodeWeightSup_pair,hdouble,show g-(g-i)=i by omega]
  exact pairWeightSup_swap _ _ _ _ _ _

lemma envelopeSplitTerm_swap (c:ℝ) (g pivot:ℕ) (d:List ℕ) (i:ℕ) (hi:i ≤ g)
    (I:Finset ℕ) (hI:I⊆Finset.range d.length) :
    envelopeSplitTerm c g pivot d (g-i,(Finset.range d.length)\I)=envelopeSplitTerm c g pivot d (i,I) := by
  have hcard : ((Finset.range d.length)\I).card=d.length-I.card := by
    rw [Finset.card_sdiff_of_subset hI,Finset.card_range]
  have hIc : I.card ≤ d.length := by simpa only [Finset.card_range] using Finset.card_le_card hI
  have hs := separatingNodeWeightSup_swap c g pivot d i hi I hI
  simp only [envelopeSplitTerm,hcard,show g-(g-i)=i by omega,
    show d.length-(d.length-I.card)=I.card by omega,hs,
    and_comm,Nat.min_comm,mul_comm,mul_left_comm]

lemma partitionGammaTerm_nonneg_for_envelope (A:Finset ℕ) (g n i:ℕ) (I:Finset ℕ) :
    0 ≤ partitionGammaTerm A g n i I := by
  unfold partitionGammaTerm
  dsimp only
  split_ifs
  · have h1 := gamma_nat_nonneg (2*i+I.card-1)
    have h2 := gamma_nat_nonneg (2*(g-i)+(n-I.card)-1)
    have h := gamma_nat_nonneg (2*g+n-1)
    positivity
  · exact le_rfl

lemma envelopeSplitTerm_profile (c C:ℝ) (hC:0 ≤ C)
    (hprofile:∀ g≥2,∀ pivot:ℕ,∀ d:List ℕ,∀ I⊆Finset.range d.length,∀ i:ℕ,
      separatingNodeWeightSup c g pivot d i I ≤
        C*((I.card:ℝ)+2)*Real.sqrt (complexity g (d.length+1))/
          Real.sqrt ((inactive d).choose (inactive (selectedNat d I))))
    (g pivot:ℕ) (d:List ℕ) (hg:2 ≤ g) (i:ℕ) (hi:i ≤ g)
    (I:Finset ℕ) (hI:I⊆Finset.range d.length)
    (hor:separatingOrientation g d.length (i,I)) :
    envelopeSplitTerm c g pivot d (i,I) ≤ C*partitionGammaTerm (inactiveIndices d) g d.length i I := by
  change 2*i+I.card-1 ≤ 2*(g-i)+(d.length-I.card)-1 at hor
  let e1 := selectedNat d I
  let e2 := selectedNat d ((Finset.range d.length)\I)
  have he1 : e1.length=I.card := selectedNat_length d I hI
  have he2 : e2.length=d.length-I.card := by
    have hp := (selectedNat_partition_perm d I).length_eq
    simp only [List.length_append] at hp
    change e1.length+e2.length=d.length at hp
    omega
  have hc1 : complexity i (e1.length+1)=2*i+I.card-1 := by rw [he1];unfold complexity;omega
  have hc2 : complexity (g-i) (e2.length+1)=2*(g-i)+(d.length-I.card)-1 := by rw [he2];unfold complexity;omega
  have hpar : complexity g (d.length+1)=2*g+d.length-1 := by unfold complexity;omega
  have hAc : (inactiveIndices d).card=inactive d := inactiveIndices_card d
  have hIc : (I∩inactiveIndices d).card=inactive e1 := (selectedNat_inactive d I).symm
  unfold envelopeSplitTerm
  dsimp only
  by_cases hst:Stable i (I.card+1) ∧ Stable (g-i) (d.length-I.card+1)
  · rw [ite_eq_left hst]
    by_cases hq:i≠0 ∨ 2 ≤ (I∩inactiveIndices d).card
    · have h1 : 1 ≤ 2*i+I.card-1 := by unfold Stable at hst;omega
      have h2 : 1 ≤ 2*(g-i)+(d.length-I.card)-1 := by unfold Stable at hst;omega
      have hh : 1 ≤ complexity g (d.length+1) := by unfold complexity;omega
      have hGamma : 0 ≤ Real.Gamma (complexity i (I.card+1):ℝ)*
          Real.Gamma (complexity (g-i) (d.length-I.card+1):ℝ)/Real.Gamma (complexity g (d.length+1):ℝ) :=
        div_nonneg (mul_nonneg (gamma_nat_nonneg _) (gamma_nat_nonneg _)) (gamma_nat_nonneg _)
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprofile g hg pivot d I hI i) hGamma)
        (Real.exp_nonneg ((1/12:ℝ)*min (complexity i (I.card+1)) (complexity (g-i) (d.length-I.card+1))))
      apply hb.trans_eq
      unfold partitionGammaTerm
      dsimp only
      rw [ite_eq_left ⟨h1,h2,hor,hq⟩,hAc,hIc,←hpar]
      have hsmall : complexity i (I.card+1) ≤ complexity (g-i) (d.length-I.card+1) := by
        unfold complexity
        omega
      rw [Nat.min_eq_left hsmall]
      have ht : complexity i (I.card+1)=2*i+I.card-1 := by unfold complexity;omega
      have ht2 : complexity (g-i) (d.length-I.card+1)=2*(g-i)+(d.length-I.card)-1 := by unfold complexity;omega
      rw [ht,ht2]
      have he : Real.exp ((1/12:ℝ)*(2*i+I.card-1:ℕ))=Real.exp ((2*i+I.card-1:ℕ)/12) := by congr 1;ring
      rw [he]
      dsimp only [e1]
      ring
    · have hi0 : i=0 := by omega
      have hin : inactive e1 < 2 := by rw [selectedNat_inactive];omega
      have hezero : separatingNodeWeightSup c g pivot d i I=0 := by
        rw [separatingNodeWeightSup_pair,hi0]
        exact pairWeightSup_zero_left c (pivot::d) g e1 e2 (by rw [he1];simpa only [hi0] using hst.1) hin
      rw [hezero,mul_zero,zero_mul]
      exact mul_nonneg hC (partitionGammaTerm_nonneg_for_envelope _ _ _ _ _)
  · rw [ite_eq_right hst]
    exact mul_nonneg hC (partitionGammaTerm_nonneg_for_envelope _ _ _ _ _)

end WP.V5.FoundationsSeparatingEnvelopeProof
