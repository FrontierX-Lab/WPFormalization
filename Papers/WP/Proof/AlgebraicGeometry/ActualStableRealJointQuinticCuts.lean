import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineActual

/-! The separating contribution to the genus-five boundary on the short lists. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

def separating (L : List ℤ) : ℝ :=
  boundary geometricPsi 5 L - boundary P.psi 5 L - defect P 4 (0 :: 0 :: 0 :: 0 :: L) / 12

private def term (j : ℕ) (A B : List ℤ) : ℝ :=
  if A.sum = 3 * (j : ℤ) - 1 + A.length then
    P.psi j (0 :: 0 :: A) * defect P (5-j) (0 :: 0 :: B)
  else 0

private def side (j : ℕ) (L : List ℤ) :=
  ∑ I ∈ (Finset.range L.length).powerset,
    term P j (selected L I) (selected L (Finset.range L.length \ I))

private theorem side_eq (j : ℕ) (hj : j ≤ 2) (L : List ℤ) :
    cut geometricPsi 5 L j - cut P.psi 5 L j = side P j L := by
  rw [cut,cut,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  rw [Cutting.psi_through_two P hj,← mul_sub]
  let A := selected L I
  unfold term
  split
  · rfl
  · next h =>
    have hz : P.psi j (0 :: 0 :: A) = 0 := by
      apply P.vanish
      right; right
      simp only [List.sum_cons, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      unfold A
      omega
    change P.psi j (0 :: 0 :: A) * _ = 0
    rw [hz,zero_mul]

private theorem reverse_cut (ψ : ℕ → List ℤ → ℝ) (j : ℕ) (hj : j ≤ 5) (L : List ℤ) :
    cut ψ 5 L (5-j) = cut ψ 5 L j := by
  let S := Finset.range L.length
  have inv (I) (h : I ∈ S.powerset) : S \ (S \ I) = I :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)
  have mem (I : Finset ℕ) : S \ I ∈ S.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
  unfold cut
  refine Finset.sum_bij' (fun I _ => S \ I) (fun I _ => S \ I)
    (fun I _ => mem I) (fun I _ => mem I) inv inv ?_
  intro I hI
  rw [show 5-(5-j) = j by omega,mul_comm,show Finset.range L.length = S from rfl,inv I hI]

private theorem parts (L : List ℤ) : separating P L = side P 1 L + side P 2 L := by
  have hsum (ψ : ℕ → List ℤ → ℝ) :
      ∑ j ∈ Finset.Ioo 0 5, cut ψ 5 L j = 2 * (cut ψ 5 L 1 + cut ψ 5 L 2) := by
    rw [show Finset.Ioo 0 (5 : ℕ) = {1, 2, 3, 4} by decide]
    norm_num [show cut ψ 5 L 4 = _ from reverse_cut ψ 1 (by decide) L,
      show cut ψ 5 L 3 = _ from reverse_cut ψ 2 (by decide) L]
    ring
  rw [separating,boundary,boundary,hsum,hsum,← side_eq P 1 (by decide),
    ← side_eq P 2 (by decide),defect]
  norm_num [List.replicate_succ]
  ring

private theorem side_pair (j : ℕ) (x y : ℤ) :
    side P j [x,y] = term P j [] [x,y] + term P j [x] [y] +
      term P j [y] [x] + term P j [x,y] [] := by
  simp [side,show Finset.range 2 = {0, 1} by decide,Finset.sum_powerset_insert,
    List.filter,show ({1} : Finset ℕ).powerset = {∅,{1}} by decide,
    selected,show List.range 2 = [0, 1] by decide]
  ring

private theorem side_triple (j : ℕ) (x y z : ℤ) :
    side P j [x,y,z] = term P j [] [x,y,z] + term P j [x] [y,z] +
      term P j [y] [x,z] + term P j [z] [x,y] + term P j [x,y] [z] +
      term P j [x,z] [y] + term P j [y,z] [x] + term P j [x,y,z] [] := by
  simp [side,show Finset.range 3 = {0, 1, 2} by decide,Finset.sum_powerset_insert,
    List.filter,show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide]
  ring

private theorem model_one : P.psi 1 [0, 0, 3] = 1 / 24 := by
  have h : P.psi 1 [1] = 1 / 24 := by
    rw [← Cutting.psi_through_two P (by decide),geometricPsi_base_one]
  have hz : P.psi 1 [-1, 3] = 0 := P.vanish _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))
  rw [P.string 1 _ (by decide)]
  norm_num [Finset.sum_range_succ,hz,P.string 1 [2] (by decide),h]

private theorem model_two : P.psi 2 [0, 0, 6] = 1 / 1152 := by
  have h : P.psi 2 [4] = 1 / 1152 := by
    rw [← Cutting.psi_through_two P (by decide),
      Cutting.psi_through_two WP.Analysis.DifferentialPolynomials.topologicalPsiTheory
        (by decide),model_four]
  have hz : P.psi 2 [-1, 6] = 0 := P.vanish _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))
  rw [P.string 2 _ (by decide)]
  norm_num [Finset.sum_range_succ,hz,P.string 2 [5] (by decide),h]

private theorem string (j : ℕ) (_hj : 3 ≤ j) (d : List ℤ) :
    defect P j (0 :: d) =
      ∑ i ∈ Finset.range d.length, defect P j (d.set i (d[i]! - 1)) := by
  have hs : WP.Stable j d.length := by unfold WP.Stable; omega
  simp only [defect,geometricPsi_string j d hs,P.string j d hs,Finset.sum_sub_distrib]

private theorem twice (j : ℕ) (hj : 3 ≤ j) (x y : ℤ) :
    defect P j [0, 0, x, y] =
      defect P j [x-2, y] + 2 * defect P j [x-1, y-1] + defect P j [x, y-2] := by
  have h : defect P j [-1, x, y] = 0 :=
    defect_vanish P _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))
  norm_num [string P j hj,Finset.sum_range_succ,h,sub_sub]
  ring

private theorem one (j : ℕ) (x : ℤ) : defect P j [x, 1] = 0 := by
  have h : WP.Stable j [x].length ∨ j ≤ 2 := by unfold WP.Stable; simp; omega
  rcases h with hs|hj
  · rw [defect_perm P j _ [1,x] (List.Perm.swap _ _ []),defect,
      geometricPsi_dilaton j _ hs,P.dilaton j _ hs,
      narrow_agree P j [x] (narrow_twos x 0 (.inr (by decide))),sub_self]
  rw [defect,Cutting.psi_through_two P hj,sub_self]

private theorem narrow (j : ℕ) (x : ℤ) :
    defect P j [0, 0, x] = 0 ∧ defect P j [0, 0, x, 2] = 0 ∧ defect P j [x, 2] = 0 := by
  exact ⟨sub_eq_zero.mpr (narrow_agree P j _ ((narrow_twos x 0 (.inr (by decide))).zeros 2)),
    sub_eq_zero.mpr (narrow_agree P j _ ((narrow_twos x 1 (.inr le_rfl)).zeros 2)),
    sub_eq_zero.mpr (narrow_agree P j _ (narrow_twos x 1 (.inr le_rfl)))⟩

private theorem small₁ :
    defect P 3 [0, 0, 5, 5] = 2 * defect P 3 [5, 3] + 2 * defect P 3 [4, 4] := by
  norm_num [twice P 3 (by decide),defect_perm P 3 [3,5] [5,3] (by decide)]
  ring

private theorem small₂ : defect P 3 [0, 0, 7, 3] = defect P 3 [5, 3] := by
  norm_num [twice P 3 (by decide),(narrow P 3 6).2.2,one]

private theorem large₁ :
    defect P 4 [0, 0, 7, 6] = 3 * defect P 4 [6, 5] + defect P 4 [7, 4] := by
  norm_num [twice P 4 (by decide),defect_perm P 4 [5,6] [6,5] (by decide)]
  ring

private theorem large₂ :
    defect P 4 [0, 0, 8, 5] =
      defect P 4 [6, 5] + 2 * defect P 4 [7, 4] + defect P 4 [8, 3] := by
  norm_num [twice P 4 (by decide)]

private theorem large₃ :
    defect P 4 [0, 0, 9, 4] = defect P 4 [7, 4] + 2 * defect P 4 [8, 3] := by
  norm_num [twice P 4 (by decide),(narrow P 4 9).2.2]

private theorem large₄ : defect P 4 [0, 0, 10, 3] = defect P 4 [8, 3] := by
  norm_num [twice P 4 (by decide),(narrow P 4 9).2.2,one]

theorem cut_rows :
    separating P [6, 5, 5] = (defect P 3 [4, 4] + defect P 3 [5, 3]) / 576 ∧
    separating P [7, 5, 4] = 0 ∧
    separating P [7, 6, 3] =
      (3 * defect P 4 [6, 5] + defect P 4 [7, 4]) / 24 + defect P 3 [5, 3] / 1152 ∧
    separating P [8, 4, 4] = 0 ∧
    separating P [8, 5, 3] =
      (defect P 4 [6, 5] + 2 * defect P 4 [7, 4] + defect P 4 [8, 3]) / 24 ∧
    separating P [8, 6, 2] = 0 ∧
    separating P [9, 4, 3] = (defect P 4 [7, 4] + 2 * defect P 4 [8, 3]) / 24 ∧
    separating P [9, 5, 2] = 0 ∧
    separating P [9, 6] = 0 ∧
    separating P [10, 3, 3] = defect P 4 [8, 3] / 12 ∧
    separating P [10, 4, 2] = 0 ∧
    separating P [10, 5] = 0 ∧
    separating P [11, 3, 2] = 0 ∧
    separating P [11, 4] = 0 ∧
    separating P [12, 2, 2] = 0 ∧
    separating P [12, 3] = 0 := by
  have u (j : ℕ) (x : ℤ) := (narrow P j x).1
  have v (j : ℕ) (x : ℤ) := (narrow P j x).2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [parts,side_pair,side_triple,term,u,v,model_one,model_two,
      small₁,small₂,large₁,large₂,large₃,large₄] <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
