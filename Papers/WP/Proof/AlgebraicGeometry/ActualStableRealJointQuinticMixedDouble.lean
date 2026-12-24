import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The genus-three double string reductions in the mixed separating terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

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

private theorem step₁ (k : ℕ) (x : ℤ) :
    err P (k+1) [x] =
      err P k [x-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₂ (k : ℕ) (x y : ℤ) :
    err P (k+1) [x,y] =
      err P k [x-1,y] +
      err P k [x,y-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₃ (k : ℕ) (x y z : ℤ) :
    err P (k+1) [x,y,z] =
      err P k [x-1,y,z] +
      err P k [x,y-1,z] +
      err P k [x,y,z-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₄ (k : ℕ) (x y z w : ℤ) :
    err P (k+1) [x,y,z,w] =
      err P k [x-1,y,z,w] +
      err P k [x,y-1,z,w] +
      err P k [x,y,z-1,w] +
      err P k [x,y,z,w-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem one (k : ℕ) (d : List ℤ) :
    err P k (d ++ [1]) = ((4 + k + d.length : ℕ) : ℝ) * err P k d := by
  let L := List.replicate k (0 : ℤ) ++ d
  have hs : WP.Stable 3 L.length := by unfold WP.Stable; omega
  unfold err
  rw [← List.append_assoc,defect_perm P 3 _ _ (List.perm_append_comm (l₁ := L) (l₂ := [1]))]
  change defect P 3 (1 :: L) = _
  rw [defect, defect, geometricPsi_dilaton 3 L hs, P.dilaton 3 L hs, ← mul_sub]
  congr 1
  simp [L]
  ring

private theorem perm (k : ℕ) (d e : List ℤ) (h : d.Perm e) : err P k d = err P k e :=
  defect_perm P 3 _ _ (h.append_left _)

private theorem r1_8 :
    err P 1 [8] =
      err P 0 [7] := by
  rw [step₁ P 0 8]
  change err P 0 [7] = _
  ring

private theorem r2_9 :
    err P 2 [9] =
      err P 0 [7] := by
  rw [step₁ P 1 9]
  change err P 1 [8] = _
  rw [r1_8 P]

private theorem r0_7_1 :
    err P 0 [7,1] =
      5 * err P 0 [7] := by
  refine (one P 0 [7]).trans ?_
  change (5 : ℝ) * err P 0 [7] = _
  ring

private theorem r1_7_2 :
    err P 1 [7,2] =
      err P 0 [6,2] +
      5 * err P 0 [7] := by
  rw [step₂ P 0 7 2]
  change err P 0 [6,2] + err P 0 [7,1] = _
  rw [r0_7_1 P]

private theorem r1_8_1 :
    err P 1 [8,1] =
      6 * err P 0 [7] := by
  refine (one P 1 [8]).trans ?_
  change (6 : ℝ) * err P 1 [8] = _
  rw [r1_8 P]

private theorem r2_8_2 :
    err P 2 [8,2] =
      err P 0 [6,2] +
      11 * err P 0 [7] := by
  rw [step₂ P 1 8 2]
  change err P 1 [7,2] + err P 1 [8,1] = _
  rw [r1_7_2 P,
    r1_8_1 P]
  ring

private theorem r0_6_2_1 :
    err P 0 [6,2,1] =
      6 * err P 0 [6,2] := by
  refine (one P 0 [6,2]).trans ?_
  change (6 : ℝ) * err P 0 [6,2] = _
  ring

private theorem r1_6_2_2 :
    err P 1 [6,2,2] =
      err P 0 [5,2,2] +
      12 * err P 0 [6,2] := by
  rw [step₃ P 0 6 2 2]
  change err P 0 [5,2,2] + err P 0 [6,1,2] + err P 0 [6,2,1] = _
  rw [perm P 0 [6,1,2] [6,2,1] (by decide),
    r0_6_2_1 P]
  ring

private theorem r1_7_2_1 :
    err P 1 [7,2,1] =
      7 * err P 0 [6,2] +
      35 * err P 0 [7] := by
  refine (one P 1 [7,2]).trans ?_
  change (7 : ℝ) * err P 1 [7,2] = _
  rw [r1_7_2 P]
  ring

private theorem r2_7_2_2 :
    err P 2 [7,2,2] =
      err P 0 [5,2,2] +
      26 * err P 0 [6,2] +
      70 * err P 0 [7] := by
  rw [step₃ P 1 7 2 2]
  change err P 1 [6,2,2] + err P 1 [7,1,2] + err P 1 [7,2,1] = _
  rw [perm P 1 [7,1,2] [7,2,1] (by decide),
    r1_6_2_2 P,
    r1_7_2_1 P]
  ring

private theorem r1_6_3 :
    err P 1 [6,3] =
      err P 0 [5,3] +
      err P 0 [6,2] := by
  rw [step₂ P 0 6 3]
  change err P 0 [5,3] + err P 0 [6,2] = _
  ring

private theorem r2_7_3 :
    err P 2 [7,3] =
      err P 0 [5,3] +
      2 * err P 0 [6,2] +
      5 * err P 0 [7] := by
  rw [step₂ P 1 7 3]
  change err P 1 [6,3] + err P 1 [7,2] = _
  rw [r1_6_3 P,
    r1_7_2 P]
  ring

private theorem r0_4_4_1 :
    err P 0 [4,4,1] =
      6 * err P 0 [4,4] := by
  refine (one P 0 [4,4]).trans ?_
  change (6 : ℝ) * err P 0 [4,4] = _
  ring

private theorem r1_4_4_2 :
    err P 1 [4,4,2] =
      2 * err P 0 [4,3,2] +
      6 * err P 0 [4,4] := by
  rw [step₃ P 0 4 4 2]
  change err P 0 [3,4,2] + err P 0 [4,3,2] + err P 0 [4,4,1] = _
  rw [perm P 0 [3,4,2] [4,3,2] (by decide),
    r0_4_4_1 P]
  ring

private theorem r0_5_3_1 :
    err P 0 [5,3,1] =
      6 * err P 0 [5,3] := by
  refine (one P 0 [5,3]).trans ?_
  change (6 : ℝ) * err P 0 [5,3] = _
  ring

private theorem r1_5_3_2 :
    err P 1 [5,3,2] =
      err P 0 [4,3,2] +
      err P 0 [5,2,2] +
      6 * err P 0 [5,3] := by
  rw [step₃ P 0 5 3 2]
  change err P 0 [4,3,2] + err P 0 [5,2,2] + err P 0 [5,3,1] = _
  rw [r0_5_3_1 P]

private theorem r1_5_4 :
    err P 1 [5,4] =
      err P 0 [4,4] +
      err P 0 [5,3] := by
  rw [step₂ P 0 5 4]
  change err P 0 [4,4] + err P 0 [5,3] = _
  ring

private theorem r1_5_4_1 :
    err P 1 [5,4,1] =
      7 * err P 0 [4,4] +
      7 * err P 0 [5,3] := by
  refine (one P 1 [5,4]).trans ?_
  change (7 : ℝ) * err P 1 [5,4] = _
  rw [r1_5_4 P]
  ring

private theorem r2_5_4_2 :
    err P 2 [5,4,2] =
      3 * err P 0 [4,3,2] +
      13 * err P 0 [4,4] +
      err P 0 [5,2,2] +
      13 * err P 0 [5,3] := by
  rw [step₃ P 1 5 4 2]
  change err P 1 [4,4,2] + err P 1 [5,3,2] + err P 1 [5,4,1] = _
  rw [r1_4_4_2 P,
    r1_5_3_2 P,
    r1_5_4_1 P]
  ring

private theorem r2_6_4 :
    err P 2 [6,4] =
      err P 0 [4,4] +
      2 * err P 0 [5,3] +
      err P 0 [6,2] := by
  rw [step₂ P 1 6 4]
  change err P 1 [5,4] + err P 1 [6,3] = _
  rw [r1_5_4 P,
    r1_6_3 P]
  ring

private theorem r1_4_3_3 :
    err P 1 [4,3,3] =
      err P 0 [3,3,3] +
      2 * err P 0 [4,3,2] := by
  rw [step₃ P 0 4 3 3]
  change err P 0 [3,3,3] + err P 0 [4,2,3] + err P 0 [4,3,2] = _
  rw [perm P 0 [4,2,3] [4,3,2] (by decide)]
  ring

private theorem r2_5_3_3 :
    err P 2 [5,3,3] =
      err P 0 [3,3,3] +
      4 * err P 0 [4,3,2] +
      2 * err P 0 [5,2,2] +
      12 * err P 0 [5,3] := by
  rw [step₃ P 1 5 3 3]
  change err P 1 [4,3,3] + err P 1 [5,2,3] + err P 1 [5,3,2] = _
  rw [perm P 1 [5,2,3] [5,3,2] (by decide),
    r1_4_3_3 P,
    r1_5_3_2 P]
  ring

private theorem r2_4_4_3 :
    err P 2 [4,4,3] =
      2 * err P 0 [3,3,3] +
      6 * err P 0 [4,3,2] +
      6 * err P 0 [4,4] := by
  rw [step₃ P 1 4 4 3]
  change err P 1 [3,4,3] + err P 1 [4,3,3] + err P 1 [4,4,2] = _
  rw [perm P 1 [3,4,3] [4,3,3] (by decide),
    r1_4_3_3 P,
    r1_4_4_2 P]
  ring

private theorem r0_4_3_2_1 :
    err P 0 [4,3,2,1] =
      7 * err P 0 [4,3,2] := by
  refine (one P 0 [4,3,2]).trans ?_
  change (7 : ℝ) * err P 0 [4,3,2] = _
  ring

private theorem r1_4_3_2_2 :
    err P 1 [4,3,2,2] =
      err P 0 [3,3,2,2] +
      err P 0 [4,2,2,2] +
      14 * err P 0 [4,3,2] := by
  rw [step₄ P 0 4 3 2 2]
  change err P 0 [3,3,2,2] + err P 0 [4,2,2,2] + err P 0 [4,3,1,2] + err P 0 [4,3,2,1] = _
  rw [perm P 0 [4,3,1,2] [4,3,2,1] (by decide),
    r0_4_3_2_1 P]
  ring

private theorem r0_5_2_2_1 :
    err P 0 [5,2,2,1] =
      7 * err P 0 [5,2,2] := by
  refine (one P 0 [5,2,2]).trans ?_
  change (7 : ℝ) * err P 0 [5,2,2] = _
  ring

private theorem r1_5_2_2_2 :
    err P 1 [5,2,2,2] =
      err P 0 [4,2,2,2] +
      21 * err P 0 [5,2,2] := by
  rw [step₄ P 0 5 2 2 2]
  change err P 0 [4,2,2,2] + err P 0 [5,1,2,2] + err P 0 [5,2,1,2] + err P 0 [5,2,2,1] = _
  rw [perm P 0 [5,1,2,2] [5,2,2,1] (by decide),
    perm P 0 [5,2,1,2] [5,2,2,1] (by decide),
    r0_5_2_2_1 P]
  ring

private theorem r1_5_3_2_1 :
    err P 1 [5,3,2,1] =
      8 * err P 0 [4,3,2] +
      8 * err P 0 [5,2,2] +
      48 * err P 0 [5,3] := by
  refine (one P 1 [5,3,2]).trans ?_
  change (8 : ℝ) * err P 1 [5,3,2] = _
  rw [r1_5_3_2 P]
  ring

private theorem r2_5_3_2_2 :
    err P 2 [5,3,2,2] =
      err P 0 [3,3,2,2] +
      2 * err P 0 [4,2,2,2] +
      30 * err P 0 [4,3,2] +
      37 * err P 0 [5,2,2] +
      96 * err P 0 [5,3] := by
  rw [step₄ P 1 5 3 2 2]
  change err P 1 [4,3,2,2] + err P 1 [5,2,2,2] + err P 1 [5,3,1,2] + err P 1 [5,3,2,1] = _
  rw [perm P 1 [5,3,1,2] [5,3,2,1] (by decide),
    r1_4_3_2_2 P,
    r1_5_2_2_2 P,
    r1_5_3_2_1 P]
  ring

private theorem r1_6_3_1 :
    err P 1 [6,3,1] =
      7 * err P 0 [5,3] +
      7 * err P 0 [6,2] := by
  refine (one P 1 [6,3]).trans ?_
  change (7 : ℝ) * err P 1 [6,3] = _
  rw [r1_6_3 P]
  ring

private theorem r2_6_3_2 :
    err P 2 [6,3,2] =
      err P 0 [4,3,2] +
      2 * err P 0 [5,2,2] +
      13 * err P 0 [5,3] +
      19 * err P 0 [6,2] := by
  rw [step₃ P 1 6 3 2]
  change err P 1 [5,3,2] + err P 1 [6,2,2] + err P 1 [6,3,1] = _
  rw [r1_5_3_2 P,
    r1_6_2_2 P,
    r1_6_3_1 P]
  ring

private theorem r0_3_3_3_1 :
    err P 0 [3,3,3,1] =
      7 * err P 0 [3,3,3] := by
  refine (one P 0 [3,3,3]).trans ?_
  change (7 : ℝ) * err P 0 [3,3,3] = _
  ring

private theorem r1_3_3_3_2 :
    err P 1 [3,3,3,2] =
      3 * err P 0 [3,3,2,2] +
      7 * err P 0 [3,3,3] := by
  rw [step₄ P 0 3 3 3 2]
  change err P 0 [2,3,3,2] + err P 0 [3,2,3,2] + err P 0 [3,3,2,2] + err P 0 [3,3,3,1] = _
  rw [perm P 0 [2,3,3,2] [3,3,2,2] (by decide),
    perm P 0 [3,2,3,2] [3,3,2,2] (by decide),
    r0_3_3_3_1 P]
  ring

private theorem r1_4_3_3_1 :
    err P 1 [4,3,3,1] =
      8 * err P 0 [3,3,3] +
      16 * err P 0 [4,3,2] := by
  refine (one P 1 [4,3,3]).trans ?_
  change (8 : ℝ) * err P 1 [4,3,3] = _
  rw [r1_4_3_3 P]
  ring

private theorem r2_4_3_3_2 :
    err P 2 [4,3,3,2] =
      5 * err P 0 [3,3,2,2] +
      15 * err P 0 [3,3,3] +
      2 * err P 0 [4,2,2,2] +
      44 * err P 0 [4,3,2] := by
  rw [step₄ P 1 4 3 3 2]
  change err P 1 [3,3,3,2] + err P 1 [4,2,3,2] + err P 1 [4,3,2,2] + err P 1 [4,3,3,1] = _
  rw [perm P 1 [4,2,3,2] [4,3,2,2] (by decide),
    r1_3_3_3_2 P,
    r1_4_3_2_2 P,
    r1_4_3_3_1 P]
  ring

private theorem r2_3_3_3_3 :
    err P 2 [3,3,3,3] =
      12 * err P 0 [3,3,2,2] +
      28 * err P 0 [3,3,3] := by
  rw [step₄ P 1 3 3 3 3]
  change err P 1 [2,3,3,3] + err P 1 [3,2,3,3] + err P 1 [3,3,2,3] + err P 1 [3,3,3,2] = _
  rw [perm P 1 [2,3,3,3] [3,3,3,2] (by decide),
    perm P 1 [3,2,3,3] [3,3,3,2] (by decide),
    perm P 1 [3,3,2,3] [3,3,3,2] (by decide),
    r1_3_3_3_2 P]
  ring

private theorem r1_4_4_2_1 :
    err P 1 [4,4,2,1] =
      16 * err P 0 [4,3,2] +
      48 * err P 0 [4,4] := by
  refine (one P 1 [4,4,2]).trans ?_
  change (8 : ℝ) * err P 1 [4,4,2] = _
  rw [r1_4_4_2 P]
  ring

private theorem r2_4_4_2_2 :
    err P 2 [4,4,2,2] =
      2 * err P 0 [3,3,2,2] +
      2 * err P 0 [4,2,2,2] +
      60 * err P 0 [4,3,2] +
      96 * err P 0 [4,4] := by
  rw [step₄ P 1 4 4 2 2]
  change err P 1 [3,4,2,2] + err P 1 [4,3,2,2] + err P 1 [4,4,1,2] + err P 1 [4,4,2,1] = _
  rw [perm P 1 [3,4,2,2] [4,3,2,2] (by decide),
    perm P 1 [4,4,1,2] [4,4,2,1] (by decide),
    r1_4_3_2_2 P,
    r1_4_4_2_1 P]
  ring

theorem cubic_strings :
    defect P 3 [0,0,9] =
      defect P 3 [7] ∧
    defect P 3 [0,0,8,2] =
      defect P 3 [6,2] +
      11 * defect P 3 [7] ∧
    defect P 3 [0,0,7,2,2] =
      defect P 3 [5,2,2] +
      26 * defect P 3 [6,2] +
      70 * defect P 3 [7] ∧
    defect P 3 [0,0,7,3] =
      defect P 3 [5,3] +
      2 * defect P 3 [6,2] +
      5 * defect P 3 [7] ∧
    defect P 3 [0,0,5,4,2] =
      3 * defect P 3 [4,3,2] +
      13 * defect P 3 [4,4] +
      defect P 3 [5,2,2] +
      13 * defect P 3 [5,3] ∧
    defect P 3 [0,0,6,4] =
      defect P 3 [4,4] +
      2 * defect P 3 [5,3] +
      defect P 3 [6,2] ∧
    defect P 3 [0,0,5,3,3] =
      defect P 3 [3,3,3] +
      4 * defect P 3 [4,3,2] +
      2 * defect P 3 [5,2,2] +
      12 * defect P 3 [5,3] ∧
    defect P 3 [0,0,4,4,3] =
      2 * defect P 3 [3,3,3] +
      6 * defect P 3 [4,3,2] +
      6 * defect P 3 [4,4] ∧
    defect P 3 [0,0,5,3,2,2] =
      defect P 3 [3,3,2,2] +
      2 * defect P 3 [4,2,2,2] +
      30 * defect P 3 [4,3,2] +
      37 * defect P 3 [5,2,2] +
      96 * defect P 3 [5,3] ∧
    defect P 3 [0,0,6,3,2] =
      defect P 3 [4,3,2] +
      2 * defect P 3 [5,2,2] +
      13 * defect P 3 [5,3] +
      19 * defect P 3 [6,2] ∧
    defect P 3 [0,0,4,3,3,2] =
      5 * defect P 3 [3,3,2,2] +
      15 * defect P 3 [3,3,3] +
      2 * defect P 3 [4,2,2,2] +
      44 * defect P 3 [4,3,2] ∧
    defect P 3 [0,0,3,3,3,3] =
      12 * defect P 3 [3,3,2,2] +
      28 * defect P 3 [3,3,3] ∧
    defect P 3 [0,0,4,4,2,2] =
      2 * defect P 3 [3,3,2,2] +
      2 * defect P 3 [4,2,2,2] +
      60 * defect P 3 [4,3,2] +
      96 * defect P 3 [4,4] :=
  ⟨r2_9 P,
   r2_8_2 P,
   r2_7_2_2 P,
   r2_7_3 P,
   r2_5_4_2 P,
   r2_6_4 P,
   r2_5_3_3 P,
   r2_4_4_3 P,
   r2_5_3_2_2 P,
   r2_6_3_2 P,
   r2_4_3_3_2 P,
   r2_3_3_3_3 P,
   r2_4_4_2_2 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
