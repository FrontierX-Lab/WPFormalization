import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The two exceptional gluing tests reduce their boundary errors by one genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Descendant Universal

variable (P : PsiTheory) (g : ℕ) (hg : 5 ≤ g)

private def err (k : ℕ) (d : List ℤ) : ℝ :=
  defect P (g-1) (List.replicate k 0 ++ d)

include hg

private theorem err_step (k : ℕ) (d : List ℤ) :
    err P g (k+1) d = ∑ j ∈ Finset.range d.length, err P g k (d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable (g-1) L.length := by unfold WP.Stable; omega
  have he : defect P (g-1) (0 :: L) =
      ∑ j ∈ Finset.range L.length, defect P (g-1) (L.set j (L[j]! - 1)) := by
    simp only [defect,geometricPsi_string (g-1) L hs,P.string (g-1) L hs,Finset.sum_sub_distrib]
  rw [err,List.replicate_succ,List.cons_append,he,hn,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, defect P (g-1) (L.set j (L[j]! - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi := Finset.mem_range.mp hj
    have he : L[j]! = 0 := by
      apply List.getElem!_of_getElem?
      unfold L
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    apply defect_vanish P
    exact Or.inr (.inl ⟨_, List.mem_set (show j < L.length by omega) _, by simp [he]⟩)
  rw [hz,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : L[k+j]! = d[j]! := by
    simp [L,getElem!_def,List.getElem?_append_right]
  rw [hf]
  simp [err,L,List.set_append_right]

private theorem pair_down (k : ℕ) (x : ℤ) :
    err P g (k+1) [x, 3] = err P g k [x-1, 3] := by
  have h : err P g k [x,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P (g-1) _ ((narrow_twos x 1 (.inr le_rfl)).zeros k))
  rw [err_step P g hg]
  norm_num [Finset.sum_range_succ,h]

private theorem triple_down (k : ℕ) (x : ℤ) :
    err P g (k+1) [x, 2, 2] = err P g k [x-1, 2, 2] := by
  have h : err P g k [x,1,2] = 0 := by
    apply sub_eq_zero.mpr
    apply use_permutation P ((List.Perm.swap _ _ [2]).append_left (List.replicate k 0))
    apply use_permutation P List.perm_middle
    let d := List.replicate k (0 : ℤ) ++ [x,2]
    have hs : WP.Stable (g-1) d.length := by unfold WP.Stable; omega
    rw [geometricPsi_dilaton (g-1) d hs,P.dilaton (g-1) d hs,
      narrow_agree P (g-1) d ((narrow_twos x 1 (.inr le_rfl)).zeros k)]
  have h' : err P g k [x,2,1] = 0 :=
    (defect_perm P (g-1) _ _ ((List.Perm.cons x (List.Perm.swap _ _ [])).append_left
      (List.replicate k 0))).trans h
  rw [err_step P g hg]
  norm_num [Finset.sum_range_succ,h,h']

omit hg

private theorem two_zeros (L : List ℤ)
    (hL : L = [3 * (g : ℤ) - 3, 3] ∨ L = [3 * (g : ℤ) - 3, 2, 2]) (I : Finset ℕ)
    (j : ℕ) (_hj : j < g) :
    geometricPsi j (List.replicate 2 0 ++ selected L I) =
      P.psi j (List.replicate 2 0 ++ selected L I) := by
  by_cases hj' : j ≤ 2
  · rw [Cutting.psi_through_two P hj']
  by_cases h : selected L I = [3 * (g : ℤ) - 3]
  · rw [h]
    exact narrow_agree P j _ ((narrow_twos _ 0 (.inr (by decide))).zeros 2)
  apply sub_eq_zero.mp
  apply defect_vanish P
  refine Or.inr (.inr ?_)
  rcases hL with rfl|rfl
  · by_cases a : 0 ∈ I <;> by_cases b : 1 ∈ I <;>
      simp [selected,show List.range 2 = [0,1] by decide,a,b] at h ⊢ <;> omega
  by_cases a : 0 ∈ I <;> by_cases b : 1 ∈ I <;> by_cases c : 2 ∈ I <;>
    simp [selected,show List.range 3 = [0,1,2] by decide,a,b,c] at h ⊢ <;> omega

private theorem lower_err (L : List ℤ)
    (hL : L = [3 * (g : ℤ) - 3, 3] ∨ L = [3 * (g : ℤ) - 3, 2, 2]) :
    boundary geometricPsi g L - boundary P.psi g L = err P g 4 L / 12 := by
  have he : ∀ j ∈ Finset.Ioo 0 g, cut geometricPsi g L j = cut P.psi g L j := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [two_zeros P g L hL I _ hj.2,two_zeros P g L hL _ (g-j) (by omega)]
  rw [boundary,boundary,Finset.sum_congr rfl he,add_sub_add_right_eq_sub,← sub_div]
  rfl

include hg

theorem lower_pair :
    boundary geometricPsi g [3 * (g : ℤ) - 3, 3] - boundary P.psi g [3 * (g : ℤ) - 3, 3] =
      defect P (g-1) [3 * (g : ℤ) - 7, 3] / 12 ∧
    boundary geometricPsi g [3 * (g : ℤ) - 3, 2, 2] - boundary P.psi g [3 * (g : ℤ) - 3, 2, 2] =
      defect P (g-1) [3 * (g : ℤ) - 7, 2, 2] / 12 := by
  rw [lower_err P g _ (.inl rfl),lower_err P g _ (.inr rfl),
    pair_down P g hg 3,pair_down P g hg 2,pair_down P g hg 1,pair_down P g hg 0,
    triple_down P g hg 3,triple_down P g hg 2,triple_down P g hg 1,triple_down P g hg 0]
  rw [show 3 * (g : ℤ) - 3 - 1 - 1 - 1 - 1 = 3 * (g : ℤ) - 7 by omega]
  exact ⟨rfl,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
