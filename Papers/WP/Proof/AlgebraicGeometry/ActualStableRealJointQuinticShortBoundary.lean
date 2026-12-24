import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticDegree

/-! String products and ordered separating contributions on the short genus-four and five lists. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Sixteen

variable (P : PsiTheory)

private def auxiliary (g k : ℕ) (d : List ℤ) := P.psi g (List.replicate k 0 ++ d)

private theorem move (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (d : List ℤ) (hd : 0 < d.length) :
    auxiliary P g (k+1) d =
      ∑ j ∈ Finset.range d.length, auxiliary P g k (d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable g L.length := by unfold WP.Stable; omega
  rw [auxiliary,List.replicate_succ,List.cons_append,P.string g L hs,hn,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, P.psi g (L.set j (L[j]! - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi := Finset.mem_range.mp hj
    have he : L[j]! = 0 := by
      apply List.getElem!_of_getElem?
      unfold L
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    apply P.vanish
    exact Or.inr (.inl ⟨_,List.mem_set (show j < L.length by omega) _,by simp [he]⟩)
  rw [hz,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : L[k+j]! = d[j]! := by
    simp [L,getElem!_def,List.getElem?_append_right]
  rw [hf]
  simp [auxiliary,L,List.set_append_right]

private theorem move1 (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (x : ℤ) :
    auxiliary P g (k+1) [x] =
      auxiliary P g k [x-1] := by
  rw [move P g hg k _ (by simp)]
  norm_num [Finset.sum_range_succ]

private theorem move2 (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (x y : ℤ) :
    auxiliary P g (k+1) [x,y] =
      auxiliary P g k [x-1,y] + auxiliary P g k [x,y-1] := by
  rw [move P g hg k _ (by simp)]
  norm_num [Finset.sum_range_succ]

private theorem move3 (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (x y z : ℤ) :
    auxiliary P g (k+1) [x,y,z] =
      auxiliary P g k [x-1,y,z] + auxiliary P g k [x,y-1,z] + auxiliary P g k [x,y,z-1] := by
  rw [move P g hg k _ (by simp)]
  norm_num [Finset.sum_range_succ]

theorem double_single (g : ℕ) (hg : 1 ≤ g) (x : ℤ) :
    P.psi g [0,0,x] =
      P.psi g [x-2] := by
  change auxiliary P g 2 [x] = _
  simp only [move1 P g hg 1,move1 P g hg 0]
  norm_num [auxiliary,sub_sub]

theorem double_pair (g : ℕ) (hg : 1 ≤ g) (x y : ℤ) :
    P.psi g [0,0,x,y] =
      P.psi g [x-2,y] + 2 * P.psi g [x-1,y-1] + P.psi g [x,y-2] := by
  change auxiliary P g 2 [x,y] = _
  simp only [move2 P g hg 1,move2 P g hg 0]
  norm_num [auxiliary,sub_sub]
  ring

theorem four_pair (g : ℕ) (hg : 1 ≤ g) (x y : ℤ) :
    P.psi g [0,0,0,0,x,y] =
      P.psi g [x-4,y] + 4 * P.psi g [x-3,y-1] + 6 * P.psi g [x-2,y-2] + 4 * P.psi g [x-1,y-3] +
        P.psi g [x,y-4] := by
  change auxiliary P g 4 [x,y] = _
  simp only [move2 P g hg 3,move2 P g hg 2,move2 P g hg 1,move2 P g hg 0]
  norm_num [auxiliary,sub_sub]
  ring

theorem four_triple (g : ℕ) (hg : 1 ≤ g) (x y z : ℤ) :
    P.psi g [0,0,0,0,x,y,z] =
      P.psi g [x-4,y,z] + 4 * P.psi g [x-3,y-1,z] + 4 * P.psi g [x-3,y,z-1] + 6 * P.psi g
        [x-2,y-2,z] + 12 * P.psi g [x-2,y-1,z-1] + 6 * P.psi g [x-2,y,z-2] + 4 * P.psi g
        [x-1,y-3,z] + 12 * P.psi g [x-1,y-2,z-1] + 12 * P.psi g [x-1,y-1,z-2] + 4 * P.psi g
        [x-1,y,z-3] + P.psi g [x,y-4,z] + 4 * P.psi g [x,y-3,z-1] + 6 * P.psi g [x,y-2,z-2] + 4
        * P.psi g [x,y-1,z-3] + P.psi g [x,y,z-4] := by
  change auxiliary P g 4 [x,y,z] = _
  simp only [move3 P g hg 3,move3 P g hg 2,move3 P g hg 1,move3 P g hg 0]
  norm_num [auxiliary,sub_sub]
  ring


variable (ψ : ℕ → List ℤ → ℝ)

theorem swap (g j : ℕ) (hj : j ≤ g) (L : List ℤ) :
    cut ψ g L (g-j) = cut ψ g L j := by
  let S := Finset.range L.length
  have inv (I) (h : I ∈ S.powerset) : S \ (S \ I) = I :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)
  have mem (I : Finset ℕ) : S \ I ∈ S.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
  unfold cut
  refine Finset.sum_bij' (fun I _ => S \ I) (fun I _ => S \ I)
    (fun I _ => mem I) (fun I _ => mem I) inv inv ?_
  intro I hI
  rw [show g-(g-j) = j by omega,mul_comm,show Finset.range L.length = S from rfl,inv I hI]

theorem four (L : List ℤ) :
    boundary ψ 4 L =
      ψ 3 (0 :: 0 :: 0 :: 0 :: L) / 12 + cut ψ 4 L 1 + cut ψ 4 L 2 / 2 := by
  rw [boundary,show Finset.Ioo 0 (4 : ℕ) = {1,2,3} by decide]
  norm_num [show cut ψ 4 L 3 = _ from swap ψ 4 1 (by decide) L,List.replicate_succ]
  ring

theorem five (L : List ℤ) :
    boundary ψ 5 L =
      ψ 4 (0 :: 0 :: 0 :: 0 :: L) / 12 + cut ψ 5 L 1 + cut ψ 5 L 2 := by
  rw [boundary,show Finset.Ioo 0 (5 : ℕ) = {1,2,3,4} by decide]
  norm_num [show cut ψ 5 L 4 = _ from swap ψ 5 1 (by decide) L,
    show cut ψ 5 L 3 = _ from swap ψ 5 2 (by decide) L,List.replicate_succ]
  ring

def side (g j : ℕ) (A B : List ℤ) : ℝ :=
  if A.sum = 3 * (j : ℤ) - 1 + A.length then
    ψ j (0 :: 0 :: A) * ψ (g-j) (0 :: 0 :: B) else 0

private theorem factor (g j : ℕ) (A B : List ℤ) :
    P.psi j (0 :: 0 :: A) * P.psi (g-j) (0 :: 0 :: B) = side P.psi g j A B := by
  unfold side
  split
  · rfl
  · next h =>
      have hz : P.psi j (0 :: 0 :: A) = 0 := by
        apply P.vanish
        right
        right
        simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
        omega
      rw [hz,zero_mul]

theorem pair (g j : ℕ) (x y : ℤ) :
    cut P.psi g [x,y] j = side P.psi g j [] [x,y] + side P.psi g j [x] [y] +
      side P.psi g j [y] [x] + side P.psi g j [x,y] [] := by
  simp [cut,show Finset.range 2 = {0, 1} by decide,Finset.sum_powerset_insert,
    List.filter,show ({1} : Finset ℕ).powerset = {∅,{1}} by decide,
    selected,show List.range 2 = [0, 1] by decide,List.replicate_succ,factor P]
  ring

theorem triple (g j : ℕ) (x y z : ℤ) :
    cut P.psi g [x,y,z] j = side P.psi g j [] [x,y,z] + side P.psi g j [x] [y,z] +
      side P.psi g j [y] [x,z] + side P.psi g j [z] [x,y] + side P.psi g j [x,y] [z] +
      side P.psi g j [x,z] [y] + side P.psi g j [y,z] [x] + side P.psi g j [x,y,z] [] := by
  simp [cut,show Finset.range 3 = {0, 1, 2} by decide,Finset.sum_powerset_insert,
    List.filter,show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide,List.replicate_succ,factor P]
  ring

end Sixteen

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
