import Papers.WP.Proof.Combinatorics.RootedSkeleton.Scale

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedSkeleton
open WP.External WP.Critical WP.V5.Stage1.SkeletonSeries

def outsideExponent {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ) (U : Finset (Fin q)) (n : ℕ) : ℤ :=
  3*(∑ i∈Finset.univ\U, (a i : ℤ))+(∑ i∈Finset.univ\U, (S.degree i : ℤ))+
    (n-(∑ i∈U, d i) : ℕ)-3*((Finset.univ\U).card : ℤ)

/-- The signed outside-series exponent plus the exact original root WP
dimensions loses ONE parent P-power per actual original physical edge. -/
lemma rooted_dimension_balance {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ)
    (U : Finset (Fin q)) (g n : ℕ) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (a i) (S.degree i+d i))
    (hEuler : (∑ i, a i)+r+1=g+q) (hN : (∑ i∈U, d i)≤n) :
    outsideExponent S a d U n+(∑ i∈U, (dimension (a i) (S.degree i+d i) : ℤ))=
      (dimension g n : ℤ)-(r : ℤ) := by
  have hgen : (∑ i, (a i : ℤ))+(r : ℤ)+1=(g : ℤ)+(q : ℤ) := by exact_mod_cast hEuler
  have hpartA : (∑ i∈Finset.univ\U, (a i : ℤ))+(∑ i∈U, (a i : ℤ))=∑ i, (a i : ℤ) :=
    Finset.sum_sdiff (Finset.subset_univ U)
  have hpartP : (∑ i∈Finset.univ\U, (S.degree i : ℤ))+(∑ i∈U, (S.degree i : ℤ))=∑ i, (S.degree i : ℤ) :=
    Finset.sum_sdiff (Finset.subset_univ U)
  have hp : (∑ i, (S.degree i : ℤ))=2*(r : ℤ) := by exact_mod_cast S.sum_degree
  have hcard : ((Finset.univ\U).card : ℤ)+(U.card : ℤ)=(q : ℤ) := by
    have h : (Finset.univ\U).card+U.card=q := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U))
    exact_mod_cast h
  have hn : ((n-(∑ i∈U, d i) : ℕ) : ℤ)=(n : ℤ)-(∑ i∈U, (d i : ℤ)) := by
    simp only [Nat.cast_sub hN,Nat.cast_sum]
  have hroot : (∑ i∈U, (dimension (a i) (S.degree i+d i) : ℤ))=
      3*(∑ i∈U, (a i : ℤ))+(∑ i∈U, (S.degree i : ℤ))+(∑ i∈U, (d i : ℤ))-3*(U.card : ℤ) := by
    calc
      _ = ∑ i∈U, (3*(a i : ℤ)+((S.degree i+d i : ℕ) : ℤ)-3) :=
        Finset.sum_congr rfl (fun i hi => GraphLabels.dimension_int _ _ (hRoot i hi))
      _ = _ := by
        simp only [Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
          Finset.sum_const,nsmul_eq_mul]
        ring
  have hpar := GraphLabels.dimension_int g n hParent
  unfold outsideExponent
  omega

lemma rooted_power_balance {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ)
    (U : Finset (Fin q)) (g n : ℕ) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (a i) (S.degree i+d i))
    (hEuler : (∑ i, a i)+r+1=g+q) (hN : (∑ i∈U, d i)≤n) :
    (2*Real.pi^2)^(outsideExponent S a d U n)*
      (∏ i∈U, (2*Real.pi^2)^(dimension (a i) (S.degree i+d i)))=
      (2*Real.pi^2)^(dimension g n)*(2*Real.pi^2)^(-(r : ℤ)) := by
  have hP : (2*Real.pi^2 : ℝ)≠0 := by positivity
  rw [Finset.prod_pow_eq_pow_sum,←zpow_natCast (2*Real.pi^2) (∑ i∈U, dimension (a i) (S.degree i+d i)),
    Nat.cast_sum,←zpow_add₀ hP,rooted_dimension_balance S a d U g n hParent hRoot hEuler hN,
    sub_eq_add_neg,zpow_add₀ hP,zpow_natCast]

end WP.V5.Stage1.RootedSkeleton
