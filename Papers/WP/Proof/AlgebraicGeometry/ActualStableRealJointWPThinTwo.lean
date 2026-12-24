import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinString
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinStep

/-! Remove insertions of degree one or two by mixed recursions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

def Matches (g : ℕ) (d : List ℕ) : Prop :=
  ∀ m : ℕ, d.sum + m = dimension g d.length → mixedGap P g d m = 0

variable {P} {g : ℕ} {d : List ℕ}

theorem move_match {e : List ℕ} (h : d.Perm e) (he : Matches P g e) : Matches P g d := by
  intro m hm
  rw [mixed_perm P g h]
  rw [h.sum_eq,h.length_eq] at hm
  exact he m hm

theorem one_of (hg : 3 ≤ g) (h : Matches P g d)
    (hh : ∀ i : ℕ, 2 ≤ i → Matches P g (i :: d)) : Matches P g (1 :: d) := by
  intro m hm
  have hs : Stable g d.length := by unfold Stable; omega
  simp only [dimension,List.sum_cons,List.length_cons] at hm
  rw [mixed_dilaton P g d m hs,h m (by unfold dimension; omega),mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  rw [hh _ (by omega) _ (by simp only [dimension,List.sum_cons,List.length_cons]; omega),mul_zero]

theorem two_of (hg : 3 ≤ g) (h : Matches P g d)
    (hh : ∀ i : ℕ, 3 ≤ i → Matches P g (i :: d)) : Matches P g (2 :: d) := by
  intro m hm
  simp only [dimension,List.sum_cons,List.length_cons] at hm
  have H := mixed_step P g d (m + 1)
  rw [h _ (by unfold dimension; omega),mul_zero,Fin.sum_univ_succ] at H
  have ht (i : Fin m) :
      mixedGap P g ((i.succ.val + 2) :: d) (m + 1 - (i.succ.val + 1)) = 0 := by
    apply hh
    · simp only [Fin.val_succ]; omega
    simp only [Fin.val_succ,dimension,List.sum_cons,List.length_cons]
    omega
  simp only [ht,mul_zero,Finset.sum_const_zero,add_zero] at H
  norm_num [insertionCoeff] at H
  exact H.symm

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
