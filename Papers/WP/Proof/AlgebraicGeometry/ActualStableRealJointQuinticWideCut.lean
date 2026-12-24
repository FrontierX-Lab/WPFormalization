import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSolve

/-! Separating terms on the four-point boundary after the genus-three comparison. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

def edge (j : ℕ) (A B : List ℤ) : ℝ :=
  if A.sum = 3 * (j : ℤ) - 1 + A.length then
    P.psi j (0 :: 0 :: A) * defect P (5-j) (0 :: 0 :: B)
  else 0

def edgeSum (j : ℕ) (L : List ℤ) :=
  ∑ I ∈ (Finset.range L.length).powerset,
    edge P j (selected L I) (selected L (Finset.range L.length \ I))

private theorem edge_eq (j : ℕ) (hj : j ≤ 2) (L : List ℤ) :
    cut geometricPsi 5 L j - cut P.psi 5 L j = edgeSum P j L := by
  rw [cut,cut,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  rw [Cutting.psi_through_two P hj,← mul_sub]
  let A := selected L I
  unfold edge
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

private theorem turn (ψ : ℕ → List ℤ → ℝ) (j : ℕ) (hj : j ≤ 5) (L : List ℤ) :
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

theorem edge_sum (h : Quartic.FromFive) (L : List ℤ) :
    separating P L = edgeSum P 1 L := by
  have hc : cut geometricPsi 5 L 2 = cut P.psi 5 L 2 := by
    have hg := (Cubic.agreement_iff_pivot P).mpr (four_four h)
    rw [cut,cut,Cubic.psi_through_three P hg (g := 2) (by decide),
      Cubic.psi_through_three P hg (g := 5-2) (by decide)]
  have hsum (ψ : ℕ → List ℤ → ℝ) :
      ∑ j ∈ Finset.Ioo 0 5, cut ψ 5 L j = 2 * (cut ψ 5 L 1 + cut ψ 5 L 2) := by
    rw [show Finset.Ioo 0 (5 : ℕ) = {1, 2, 3, 4} by decide]
    norm_num [show cut ψ 5 L 4 = _ from turn ψ 1 (by decide) L,
      show cut ψ 5 L 3 = _ from turn ψ 2 (by decide) L]
    ring
  rw [separating,boundary,boundary,hsum,hsum,← edge_eq P 1 (by decide),hc,defect]
  norm_num [List.replicate_succ]
  ring

theorem single_value : P.psi 1 [0, 0, 3] = 1 / 24 := by
  have h : P.psi 1 [1] = 1 / 24 := by
    rw [← Cutting.psi_through_two P (by decide),geometricPsi_base_one]
  have hz : P.psi 1 [-1, 3] = 0 := P.vanish _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))
  rw [P.string 1 _ (by decide)]
  norm_num [Finset.sum_range_succ,hz,P.string 1 [2] (by decide),h]

theorem pair_value : P.psi 1 [0, 0, 2, 2] = 1 / 6 := by
  have h : P.psi 1 [1] = 1 / 24 := by
    rw [← Cutting.psi_through_two P (by decide),geometricPsi_base_one]
  have hz : P.psi 1 [-1, 2, 2] = 0 := P.vanish _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))
  have h₁ : P.psi 1 [0, 1, 2] = 1 / 12 := by
    rw [P.string 1 _ (by decide)]
    norm_num [Finset.sum_range_succ,P.string 1 [2] (by decide),P.dilaton 1 [1] (by decide),h]
  have h₂ : P.psi 1 [0, 2, 1] = 1 / 12 :=
    (P.symmetry 1 _ _ (List.Perm.cons 0 (List.Perm.swap _ _ []))).trans h₁
  rw [P.string 1 _ (by decide)]
  norm_num [Finset.sum_range_succ,hz,h₁,h₂]

set_option maxHeartbeats 2000000 in
-- Expand all sixteen subsets of the four labelled insertions once.
private theorem four_points (x y z w : ℤ) :
    edgeSum P 1 [x,y,z,w] =
      edge P 1 [] [x,y,z,w] +
      edge P 1 [x] [y,z,w] +
      edge P 1 [y] [x,z,w] +
      edge P 1 [x,y] [z,w] +
      edge P 1 [z] [x,y,w] +
      edge P 1 [x,z] [y,w] +
      edge P 1 [y,z] [x,w] +
      edge P 1 [x,y,z] [w] +
      edge P 1 [w] [x,y,z] +
      edge P 1 [x,w] [y,z] +
      edge P 1 [y,w] [x,z] +
      edge P 1 [x,y,w] [z] +
      edge P 1 [z,w] [x,y] +
      edge P 1 [x,z,w] [y] +
      edge P 1 [y,z,w] [x] +
      edge P 1 [x,y,z,w] [] := by
  simp [edgeSum,show Finset.range 4 = {0, 1, 2, 3} by decide,Finset.sum_powerset_insert,
    List.filter,show ({3} : Finset ℕ).powerset = {∅,{3}} by decide,
    selected,show List.range 4 = [0, 1, 2, 3] by decide]
  ring

/-- Both separating genera retained, before identifying any genus-three value. -/
theorem both_edges (L : List ℤ) :
    separating P L = edgeSum P 1 L + edgeSum P 2 L := by
  have hsum (ψ : ℕ → List ℤ → ℝ) :
      ∑ j ∈ Finset.Ioo 0 5, cut ψ 5 L j = 2 * (cut ψ 5 L 1 + cut ψ 5 L 2) := by
    rw [show Finset.Ioo 0 (5 : ℕ) = {1, 2, 3, 4} by decide]
    norm_num [show cut ψ 5 L 4 = _ from turn ψ 1 (by decide) L,
      show cut ψ 5 L 3 = _ from turn ψ 2 (by decide) L]
    ring
  rw [separating,boundary,boundary,hsum,hsum,← edge_eq P 1 (by decide),
    ← edge_eq P 2 (by decide),defect]
  norm_num [List.replicate_succ]
  ring

set_option maxHeartbeats 2500000 in
-- Specialize the subset expansion at all labelled branch configurations.
theorem wide_first :
    edgeSum P 1 [10, 3, 2, 2] = defect P 4 [0, 0,10, 2, 2] / 24 +
      defect P 4 [0, 0,10, 3] / 6 ∧
    edgeSum P 1 [9, 4, 2, 2] = defect P 4 [0, 0,9, 4] / 6 ∧
    edgeSum P 1 [9, 3, 3, 2] = defect P 4 [0, 0,9, 3, 2] / 24 +
      defect P 4 [0, 0,9, 3, 2] / 24 ∧
    edgeSum P 1 [8,5, 2, 2] = defect P 4 [0, 0,8,5] / 6 ∧
    edgeSum P 1 [8, 4, 3, 2] = defect P 4 [0, 0,8, 4, 2] / 24 ∧
    edgeSum P 1 [8, 3, 3, 3] = defect P 4 [0, 0,8, 3, 3] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 24 ∧
    edgeSum P 1 [7,6, 2, 2] = defect P 4 [0, 0,7,6] / 6 ∧
    edgeSum P 1 [7,5, 3, 2] = defect P 4 [0, 0,7,5, 2] / 24 ∧
    edgeSum P 1 [7, 4, 4, 2] = 0 ∧
    edgeSum P 1 [7, 4, 3, 3] = defect P 4 [0, 0,7, 4, 3] / 24 +
      defect P 4 [0, 0,7, 4, 3] / 24 ∧
    edgeSum P 1 [6,5, 4, 2] = 0 ∧
    edgeSum P 1 [6,5, 3, 3] = defect P 4 [0, 0,6,5, 3] / 24 +
      defect P 4 [0, 0,6,5, 3] / 24 ∧
    edgeSum P 1 [6, 4, 4, 3] = defect P 4 [0, 0,6, 4, 4] / 24 ∧
    edgeSum P 1 [5, 4, 4, 4] = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [four_points]
    norm_num [edge,single_value,pair_value] <;> ring

theorem wide_cut (h : Quartic.FromFive) :
    separating P [10, 3, 2, 2] = defect P 4 [0, 0,10, 2, 2] / 24 +
      defect P 4 [0, 0,10, 3] / 6 ∧
    separating P [9, 4, 2, 2] = defect P 4 [0, 0,9, 4] / 6 ∧
    separating P [9, 3, 3, 2] = defect P 4 [0, 0,9, 3, 2] / 24 +
      defect P 4 [0, 0,9, 3, 2] / 24 ∧
    separating P [8,5, 2, 2] = defect P 4 [0, 0,8,5] / 6 ∧
    separating P [8, 4, 3, 2] = defect P 4 [0, 0,8, 4, 2] / 24 ∧
    separating P [8, 3, 3, 3] = defect P 4 [0, 0,8, 3, 3] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 24 ∧
    separating P [7,6, 2, 2] = defect P 4 [0, 0,7,6] / 6 ∧
    separating P [7,5, 3, 2] = defect P 4 [0, 0,7,5, 2] / 24 ∧
    separating P [7, 4, 4, 2] = 0 ∧
    separating P [7, 4, 3, 3] = defect P 4 [0, 0,7, 4, 3] / 24 +
      defect P 4 [0, 0,7, 4, 3] / 24 ∧
    separating P [6,5, 4, 2] = 0 ∧
    separating P [6,5, 3, 3] = defect P 4 [0, 0,6,5, 3] / 24 +
      defect P 4 [0, 0,6,5, 3] / 24 ∧
    separating P [6, 4, 4, 3] = defect P 4 [0, 0,6, 4, 4] / 24 ∧
    separating P [5, 4, 4, 4] = 0 := by
  simpa only [edge_sum P h] using wide_first P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
