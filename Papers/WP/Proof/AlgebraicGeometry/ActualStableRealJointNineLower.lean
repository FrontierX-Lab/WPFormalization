import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The two primitive tests headed by eight have identical lower-genus errors. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Descendant Universal

variable (P : PsiTheory)

private def err (k : ℕ) (d : List ℤ) : ℝ :=
  defect P 3 (List.replicate k 0 ++ d)

private theorem err_step (k : ℕ) (d : List ℤ) :
    err P (k+1) d = ∑ j ∈ Finset.range d.length, err P k (d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable 3 L.length := by unfold WP.Stable; omega
  have he : defect P 3 (0 :: L) =
      ∑ j ∈ Finset.range L.length, defect P 3 (L.set j (L[j]! - 1)) := by
    simp only [defect,geometricPsi_string 3 L hs,P.string 3 L hs,Finset.sum_sub_distrib]
  rw [err,List.replicate_succ,List.cons_append,he,hn,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, defect P 3 (L.set j (L[j]! - 1))) = 0 := by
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
    err P (k+1) [x,3] = err P k [x-1,3] := by
  have h : err P k [x,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 3 _ ((narrow_twos x 1 (.inr le_rfl)).zeros k))
  rw [err_step]
  norm_num [Finset.sum_range_succ,h]

private theorem triple_down (k : ℕ) (x : ℤ) :
    err P (k+1) [x,2,2] = err P k [x-1,2,2] := by
  have h : err P k [x,1,2] = 0 := by
    apply sub_eq_zero.mpr
    apply use_permutation P ((List.Perm.swap _ _ [2]).append_left (List.replicate k 0))
    apply use_permutation P List.perm_middle
    let d := List.replicate k (0 : ℤ) ++ [x,2]
    have hs : WP.Stable 3 d.length := by unfold WP.Stable; omega
    rw [geometricPsi_dilaton 3 d hs,P.dilaton 3 d hs,
      narrow_agree P 3 d ((narrow_twos x 1 (.inr le_rfl)).zeros k)]
  have h' : err P k [x,2,1] = 0 :=
    (defect_perm P 3 _ _ ((List.Perm.cons x (List.Perm.swap _ _ [])).append_left
      (List.replicate k 0))).trans h
  rw [err_step]
  norm_num [Finset.sum_range_succ,h,h']

private theorem two_zeros (L : List ℤ) (hL : L = [9, 3] ∨ L = [9, 2, 2]) (I : Finset ℕ)
    (j : ℕ) (hj : j < 4) :
    geometricPsi j (List.replicate 2 0 ++ selected L I) =
      P.psi j (List.replicate 2 0 ++ selected L I) := by
  rcases (show j ≤ 2 ∨ j = 3 by omega) with hj'|rfl
  · rw [Cutting.psi_through_two P hj']
  by_cases h : selected L I = [9]
  · rw [h]
    exact narrow_agree P 3 _ ((narrow_twos 9 0 (.inr (by decide))).zeros 2)
  apply sub_eq_zero.mp
  apply defect_vanish P
  refine Or.inr (.inr ?_)
  rcases hL with rfl|rfl
  · by_cases a : 0 ∈ I <;> by_cases b : 1 ∈ I <;>
      simp [selected,show List.range 2 = [0,1] by decide,a,b] at h ⊢
  by_cases a : 0 ∈ I <;> by_cases b : 1 ∈ I <;> by_cases c : 2 ∈ I <;>
    simp [selected,show List.range 3 = [0,1,2] by decide,a,b,c] at h ⊢

private theorem lower_err (L : List ℤ) (hL : L = [9, 3] ∨ L = [9, 2, 2]) :
    boundary geometricPsi 4 L - boundary P.psi 4 L = err P 4 L / 12 := by
  have he : ∀ j ∈ Finset.Ioo 0 4, cut geometricPsi 4 L j = cut P.psi 4 L j := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [two_zeros P L hL I _ hj.2,two_zeros P L hL _ (4-j) (by omega)]
  rw [boundary,boundary,Finset.sum_congr rfl he,add_sub_add_right_eq_sub,← sub_div]
  rfl

theorem lower_pair :
    boundary geometricPsi 4 [9,3] - boundary P.psi 4 [9,3] = -(defect P 3 [4,4]) / 36 ∧
    boundary geometricPsi 4 [9,2,2] - boundary P.psi 4 [9,2,2] = -(defect P 3 [4,4]) / 36 := by
  obtain ⟨_,_,_,_,h225,_,_,_,h35,_⟩ := Cubic.solved P (Cubic.measured_rows P)
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] at h225 h35
  rw [lower_err P _ (.inl rfl),lower_err P _ (.inr rfl),pair_down P 3,pair_down P 2,
    pair_down P 1,pair_down P 0,triple_down P 3,triple_down P 2,triple_down P 1,triple_down P 0]
  norm_num [err]
  rw [defect_perm P 3 [5,3] [3,5] (List.Perm.swap _ _ []),
    defect_perm P 3 [5,2,2] [2,2,5] (List.perm_append_comm (l₁ := [5]) (l₂ := [2,2]))]
  constructor <;> linarith only [h225,h35]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
