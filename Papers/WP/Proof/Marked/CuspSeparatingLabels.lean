import Papers.WP.Proof.Marked.CuspLabelPartition
import Mathlib.Data.Nat.Choose.Sum

/-! The exact formal separating row groups its anonymous cusp labels by
their cardinality. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

/-- One separating sector with a fixed set of retained nonzero labels and
a given number of anonymous small-component labels. -/
def separatingCuspLossSeries (P : PsiTheory) (Y : ℝ) (F : HierarchyJet)
    (K t : ℕ) (d : List ℕ) (I : Finset ℕ) (j q n : ℕ) : Series :=
  let s := I.card+q
  if Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ K then
    ratioSeries Y F (d.length+n+1) j s*
      coefficientSum (fun l => C (weight Y l)*
        ∑ u ∈ range (t+l-1),
          C (smallW P Y j (u::(selectedNat d I++List.replicate q 0)))*
            complexityShift (2*j+s)
              (F.profile ((t+l-2-u)::
                (selectedNat d (range d.length \ I)++List.replicate (n-q) 0))))
  else 0

theorem separatingSeries_append_zero_cusps (P : PsiTheory) (Y : ℝ) (F : HierarchyJet)
    (K t : ℕ) (d : List ℕ) (n : ℕ) :
    separatingSeries P Y F K t (d++List.replicate n 0) =
      ∑ j ∈ range (K+1), ∑ I ∈ (range d.length).powerset, ∑ q ∈ range (K+1),
        n.choose q • separatingCuspLossSeries P Y F K t d I j q n := by
  classical
  unfold separatingSeries
  simp only [List.length_append,List.length_replicate]
  apply sum_congr rfl
  intro j _
  rw [sum_cuspLabel_subsets d.length n]
  apply sum_congr rfl
  intro I hI
  have hI' := mem_powerset.mp hI
  calc
    _ = ∑ J ∈ (range n).powerset, separatingCuspLossSeries P Y F K t d I j J.card n := by
      apply sum_congr rfl
      intro J hJ
      have hJ' := mem_powerset.mp hJ
      have hCard := cuspLabel_partition_card d.length I J hI'
      have hSmall := selectedNat_append_zero_cusps d n I J hI' hJ'
      have hLarge :
          selectedNat (d++List.replicate n 0)
            (range (d.length+n) \ (I ∪ J.map (cuspIndexShift d.length))) =
              selectedNat d (range d.length \ I)++List.replicate (n-J.card) 0 := by
        rw [cuspLabel_complement_partition _ _ _ _ hI',
          selectedNat_append_zero_cusps d n _ _ sdiff_subset sdiff_subset,
          card_sdiff_of_subset hJ',card_range]
      simp only [separatingCuspLossSeries,hCard,hSmall,hLarge]
    _ = ∑ q ∈ range (n+1), n.choose q • separatingCuspLossSeries P Y F K t d I j q n := by
      simpa only [card_range] using sum_powerset_apply_card
        (fun q => separatingCuspLossSeries P Y F K t d I j q n) (x := range n)
    _ = _ := by
      let X (q : ℕ) := n.choose q • separatingCuspLossSeries P Y F K t d I j q n
      change (∑ q ∈ range (n+1),X q) = ∑ q ∈ range (K+1),X q
      have hLeft : (∑ q ∈ range (n+1),X q) = ∑ q ∈ range (n+K+1),X q := by
        apply sum_subset (range_mono (by omega))
        intro q _ hq
        have hz : n.choose q = 0 := Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hq; omega)
        simp only [X,hz,zero_nsmul]
      have hRight : (∑ q ∈ range (K+1),X q) = ∑ q ∈ range (n+K+1),X q := by
        apply sum_subset (range_mono (by omega))
        intro q _ hq
        have hBad : ¬(Stable j (I.card+q+1)∧2 ≤ 2*j+(I.card+q)∧2*j+(I.card+q) ≤ K) := by
          simp only [mem_range] at hq
          omega
        simp only [X,separatingCuspLossSeries,ite_eq_right hBad,smul_zero]
      exact hLeft.trans hRight.symm

end WP.HigherOrder
