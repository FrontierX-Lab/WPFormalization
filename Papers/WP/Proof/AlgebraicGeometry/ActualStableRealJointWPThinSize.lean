import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinThree

/-! At fixed length, treat every insertion of degree below three as having degree three. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

variable {P} {g : ℕ} {d : List ℕ}

theorem zero_of (hg : 3 ≤ g)
    (hl : ∀ j : ℕ, j < d.length → Matches P g (d.set j (d[j]! - 1)))
    (hh : ∀ i : ℕ, 1 ≤ i → Matches P g (i :: d)) : Matches P g (0 :: d) := by
  intro m hm
  have hs : Stable g d.length := by unfold Stable; omega
  simp only [dimension,List.sum_cons,List.length_cons] at hm
  have hj (j : ℕ) (hj : j ∈ Finset.range d.length) :
      (if d[j]! = 0 then (0 : ℝ) else mixedGap P g (d.set j (d[j]! - 1)) (m)) = 0 := by
    split
    · rfl
    next h' =>
      have hj' := Finset.mem_range.mp hj
      have ht := mixed_lower_sum d ⟨j,hj'⟩ (by simpa [hj'] using h')
      apply hl j hj'
      simp only [dimension,List.length_set]
      simp [hj'] at ht ⊢
      omega
  rw [mixed_string P g d m hs,Finset.sum_eq_zero hj,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  rw [hh _ (by omega) _ (by simp only [dimension,List.sum_cons,List.length_cons]; omega),mul_zero]

def size (d : List ℕ) := (d.map (fun i => max i 3)).sum

theorem size_cons (i : ℕ) (d : List ℕ) : size (i :: d) = max i 3 + size d := by
  simp [size]

theorem size_perm {d e : List ℕ} (h : d.Perm e) : size d = size e :=
  (h.map (fun i => max i 3)).sum_eq

theorem size_eq (d : List ℕ) (h : ∀ i ∈ d, 3 ≤ i) : size d = d.sum := by
  unfold size
  have he : d.map (fun i => max i 3) = d.map id :=
    List.map_congr_left (fun i hi => max_eq_left (h i hi))
  rw [he,List.map_id]

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
