import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Four string reductions for the remaining four-point tests on a genus-four loop. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

private def err (k : ℕ) (d : List ℤ) : ℝ :=
  defect P 4 (List.replicate k 0 ++ d)

private theorem err_step (k : ℕ) (d : List ℤ) :
    err P (k+1) d = ∑ j ∈ Finset.range d.length, err P k (d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable 4 L.length := by unfold WP.Stable; omega
  have he : defect P 4 (0 :: L) =
      ∑ j ∈ Finset.range L.length, defect P 4 (L.set j (L[j]! - 1)) := by
    simp only [defect,geometricPsi_string 4 L hs,P.string 4 L hs,Finset.sum_sub_distrib]
  rw [err,List.replicate_succ,List.cons_append,he,hn,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, defect P 4 (L.set j (L[j]! - 1))) = 0 := by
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
    err P (k+1) [x] = err P k [x-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₂ (k : ℕ) (x y : ℤ) :
    err P (k+1) [x,y] = err P k [x-1,y] + err P k [x,y-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₃ (k : ℕ) (x y z : ℤ) :
    err P (k+1) [x,y,z] = err P k [x-1,y,z] + err P k [x,y-1,z] + err P k [x,y,z-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₄ (k : ℕ) (x y z w : ℤ) :
    err P (k+1) [x,y,z,w] = err P k [x-1,y,z,w] + err P k [x,y-1,z,w] +
        err P k [x,y,z-1,w] + err P k [x,y,z,w-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem one (k : ℕ) (d : List ℤ) :
    err P k (d ++ [1]) = ((6 + k + d.length : ℕ) : ℝ) * err P k d := by
  let L := List.replicate k (0 : ℤ) ++ d
  have hs : WP.Stable 4 L.length := by unfold WP.Stable; omega
  unfold err
  rw [← List.append_assoc,defect_perm P 4 _ _ (List.perm_append_comm (l₁ := L) (l₂ := [1]))]
  change defect P 4 (1 :: L) = _
  rw [defect, defect, geometricPsi_dilaton 4 L hs, P.dilaton 4 L hs, ← mul_sub]
  congr 1
  simp [L]
  ring

private theorem perm (k : ℕ) (d e : List ℤ) (h : d.Perm e) : err P k d = err P k e :=
  defect_perm P 4 _ _ (h.append_left _)

private theorem r0_7_3_2_1 :
    err P 0 [7,3,2,1] =
      9 * err P 0 [7,3,2] := by
  refine (one P 0 [7,3,2]).trans ?_
  change (9 : ℝ) * err P 0 [7,3,2] = _
  ring

private theorem r1_7_3_2_2 :
    err P 1 [7,3,2,2] =
      err P 0 [6,3,2,2] +
      err P 0 [7,2,2,2] +
      18 * err P 0 [7,3,2] := by
  rw [step₄ P 0 7 3 2 2]
  change err P 0 [6,3,2,2] + err P 0 [7,2,2,2] + err P 0 [7,3,1,2] + err P 0 [7,3,2,1] = _
  rw [perm P 0 [7,3,1,2] [7,3,2,1] (by decide),
    r0_7_3_2_1 P]
  ring

private theorem r0_8_2_2_1 :
    err P 0 [8,2,2,1] =
      9 * err P 0 [8,2,2] := by
  refine (one P 0 [8,2,2]).trans ?_
  change (9 : ℝ) * err P 0 [8,2,2] = _
  ring

private theorem r1_8_2_2_2 :
    err P 1 [8,2,2,2] =
      err P 0 [7,2,2,2] +
      27 * err P 0 [8,2,2] := by
  rw [step₄ P 0 8 2 2 2]
  change err P 0 [7,2,2,2] + err P 0 [8,1,2,2] + err P 0 [8,2,1,2] + err P 0 [8,2,2,1] = _
  rw [perm P 0 [8,1,2,2] [8,2,2,1] (by decide),
    perm P 0 [8,2,1,2] [8,2,2,1] (by decide),
    r0_8_2_2_1 P]
  ring

private theorem r0_8_3_1 :
    err P 0 [8,3,1] =
      8 * err P 0 [8,3] := by
  refine (one P 0 [8,3]).trans ?_
  change (8 : ℝ) * err P 0 [8,3] = _
  ring

private theorem r1_8_3_2 :
    err P 1 [8,3,2] =
      err P 0 [7,3,2] +
      err P 0 [8,2,2] +
      8 * err P 0 [8,3] := by
  rw [step₃ P 0 8 3 2]
  change err P 0 [7,3,2] + err P 0 [8,2,2] + err P 0 [8,3,1] = _
  rw [r0_8_3_1 P]

private theorem r1_8_3_2_1 :
    err P 1 [8,3,2,1] =
      10 * err P 0 [7,3,2] +
      10 * err P 0 [8,2,2] +
      80 * err P 0 [8,3] := by
  refine (one P 1 [8,3,2]).trans ?_
  change (10 : ℝ) * err P 1 [8,3,2] = _
  rw [r1_8_3_2 P]
  ring

private theorem r2_8_3_2_2 :
    err P 2 [8,3,2,2] =
      err P 0 [6,3,2,2] +
      2 * err P 0 [7,2,2,2] +
      38 * err P 0 [7,3,2] +
      47 * err P 0 [8,2,2] +
      160 * err P 0 [8,3] := by
  rw [step₄ P 1 8 3 2 2]
  change err P 1 [7,3,2,2] + err P 1 [8,2,2,2] + err P 1 [8,3,1,2] + err P 1 [8,3,2,1] = _
  rw [perm P 1 [8,3,1,2] [8,3,2,1] (by decide),
    r1_7_3_2_2 P,
    r1_8_2_2_2 P,
    r1_8_3_2_1 P]
  ring

private theorem r0_9_2_1 :
    err P 0 [9,2,1] =
      8 * err P 0 [9,2] := by
  refine (one P 0 [9,2]).trans ?_
  change (8 : ℝ) * err P 0 [9,2] = _
  ring

private theorem r1_9_2_2 :
    err P 1 [9,2,2] =
      err P 0 [8,2,2] +
      16 * err P 0 [9,2] := by
  rw [step₃ P 0 9 2 2]
  change err P 0 [8,2,2] + err P 0 [9,1,2] + err P 0 [9,2,1] = _
  rw [perm P 0 [9,1,2] [9,2,1] (by decide),
    r0_9_2_1 P]
  ring

private theorem r1_9_2_2_1 :
    err P 1 [9,2,2,1] =
      10 * err P 0 [8,2,2] +
      160 * err P 0 [9,2] := by
  refine (one P 1 [9,2,2]).trans ?_
  change (10 : ℝ) * err P 1 [9,2,2] = _
  rw [r1_9_2_2 P]
  ring

private theorem r2_9_2_2_2 :
    err P 2 [9,2,2,2] =
      err P 0 [7,2,2,2] +
      57 * err P 0 [8,2,2] +
      480 * err P 0 [9,2] := by
  rw [step₄ P 1 9 2 2 2]
  change err P 1 [8,2,2,2] + err P 1 [9,1,2,2] + err P 1 [9,2,1,2] + err P 1 [9,2,2,1] = _
  rw [perm P 1 [9,1,2,2] [9,2,2,1] (by decide),
    perm P 1 [9,2,1,2] [9,2,2,1] (by decide),
    r1_8_2_2_2 P,
    r1_9_2_2_1 P]
  ring

private theorem r1_9_3 :
    err P 1 [9,3] =
      err P 0 [8,3] +
      err P 0 [9,2] := by
  rw [step₂ P 0 9 3]
  change err P 0 [8,3] + err P 0 [9,2] = _
  ring

private theorem r1_9_3_1 :
    err P 1 [9,3,1] =
      9 * err P 0 [8,3] +
      9 * err P 0 [9,2] := by
  refine (one P 1 [9,3]).trans ?_
  change (9 : ℝ) * err P 1 [9,3] = _
  rw [r1_9_3 P]
  ring

private theorem r2_9_3_2 :
    err P 2 [9,3,2] =
      err P 0 [7,3,2] +
      2 * err P 0 [8,2,2] +
      17 * err P 0 [8,3] +
      25 * err P 0 [9,2] := by
  rw [step₃ P 1 9 3 2]
  change err P 1 [8,3,2] + err P 1 [9,2,2] + err P 1 [9,3,1] = _
  rw [r1_8_3_2 P,
    r1_9_2_2 P,
    r1_9_3_1 P]
  ring

private theorem r2_9_3_2_1 :
    err P 2 [9,3,2,1] =
      11 * err P 0 [7,3,2] +
      22 * err P 0 [8,2,2] +
      187 * err P 0 [8,3] +
      275 * err P 0 [9,2] := by
  refine (one P 2 [9,3,2]).trans ?_
  change (11 : ℝ) * err P 2 [9,3,2] = _
  rw [r2_9_3_2 P]
  ring

private theorem r3_9_3_2_2 :
    err P 3 [9,3,2,2] =
      err P 0 [6,3,2,2] +
      3 * err P 0 [7,2,2,2] +
      60 * err P 0 [7,3,2] +
      148 * err P 0 [8,2,2] +
      534 * err P 0 [8,3] +
      1030 * err P 0 [9,2] := by
  rw [step₄ P 2 9 3 2 2]
  change err P 2 [8,3,2,2] + err P 2 [9,2,2,2] + err P 2 [9,3,1,2] + err P 2 [9,3,2,1] = _
  rw [perm P 2 [9,3,1,2] [9,3,2,1] (by decide),
    r2_8_3_2_2 P,
    r2_9_2_2_2 P,
    r2_9_3_2_1 P]
  ring

private theorem r0_10_1 :
    err P 0 [10,1] =
      7 * err P 0 [10] := by
  refine (one P 0 [10]).trans ?_
  change (7 : ℝ) * err P 0 [10] = _
  ring

private theorem r1_10_2 :
    err P 1 [10,2] =
      err P 0 [9,2] +
      7 * err P 0 [10] := by
  rw [step₂ P 0 10 2]
  change err P 0 [9,2] + err P 0 [10,1] = _
  rw [r0_10_1 P]

private theorem r1_10_2_1 :
    err P 1 [10,2,1] =
      9 * err P 0 [9,2] +
      63 * err P 0 [10] := by
  refine (one P 1 [10,2]).trans ?_
  change (9 : ℝ) * err P 1 [10,2] = _
  rw [r1_10_2 P]
  ring

private theorem r2_10_2_2 :
    err P 2 [10,2,2] =
      err P 0 [8,2,2] +
      34 * err P 0 [9,2] +
      126 * err P 0 [10] := by
  rw [step₃ P 1 10 2 2]
  change err P 1 [9,2,2] + err P 1 [10,1,2] + err P 1 [10,2,1] = _
  rw [perm P 1 [10,1,2] [10,2,1] (by decide),
    r1_9_2_2 P,
    r1_10_2_1 P]
  ring

private theorem r2_10_2_2_1 :
    err P 2 [10,2,2,1] =
      11 * err P 0 [8,2,2] +
      374 * err P 0 [9,2] +
      1386 * err P 0 [10] := by
  refine (one P 2 [10,2,2]).trans ?_
  change (11 : ℝ) * err P 2 [10,2,2] = _
  rw [r2_10_2_2 P]
  ring

private theorem r3_10_2_2_2 :
    err P 3 [10,2,2,2] =
      err P 0 [7,2,2,2] +
      90 * err P 0 [8,2,2] +
      1602 * err P 0 [9,2] +
      4158 * err P 0 [10] := by
  rw [step₄ P 2 10 2 2 2]
  change err P 2 [9,2,2,2] + err P 2 [10,1,2,2] + err P 2 [10,2,1,2] + err P 2 [10,2,2,1] = _
  rw [perm P 2 [10,1,2,2] [10,2,2,1] (by decide),
    perm P 2 [10,2,1,2] [10,2,2,1] (by decide),
    r2_9_2_2_2 P,
    r2_10_2_2_1 P]
  ring

private theorem r2_10_3 :
    err P 2 [10,3] =
      err P 0 [8,3] +
      2 * err P 0 [9,2] +
      7 * err P 0 [10] := by
  rw [step₂ P 1 10 3]
  change err P 1 [9,3] + err P 1 [10,2] = _
  rw [r1_9_3 P,
    r1_10_2 P]
  ring

private theorem r2_10_3_1 :
    err P 2 [10,3,1] =
      10 * err P 0 [8,3] +
      20 * err P 0 [9,2] +
      70 * err P 0 [10] := by
  refine (one P 2 [10,3]).trans ?_
  change (10 : ℝ) * err P 2 [10,3] = _
  rw [r2_10_3 P]
  ring

private theorem r3_10_3_2 :
    err P 3 [10,3,2] =
      err P 0 [7,3,2] +
      3 * err P 0 [8,2,2] +
      27 * err P 0 [8,3] +
      79 * err P 0 [9,2] +
      196 * err P 0 [10] := by
  rw [step₃ P 2 10 3 2]
  change err P 2 [9,3,2] + err P 2 [10,2,2] + err P 2 [10,3,1] = _
  rw [r2_9_3_2 P,
    r2_10_2_2 P,
    r2_10_3_1 P]
  ring

private theorem r3_10_3_2_1 :
    err P 3 [10,3,2,1] =
      12 * err P 0 [7,3,2] +
      36 * err P 0 [8,2,2] +
      324 * err P 0 [8,3] +
      948 * err P 0 [9,2] +
      2352 * err P 0 [10] := by
  refine (one P 3 [10,3,2]).trans ?_
  change (12 : ℝ) * err P 3 [10,3,2] = _
  rw [r3_10_3_2 P]
  ring

private theorem r4_10_3_2_2 :
    err P 4 [10,3,2,2] =
      err P 0 [6,3,2,2] +
      4 * err P 0 [7,2,2,2] +
      84 * err P 0 [7,3,2] +
      310 * err P 0 [8,2,2] +
      1182 * err P 0 [8,3] +
      4528 * err P 0 [9,2] +
      8862 * err P 0 [10] := by
  rw [step₄ P 3 10 3 2 2]
  change err P 3 [9,3,2,2] + err P 3 [10,2,2,2] + err P 3 [10,3,1,2] + err P 3 [10,3,2,1] = _
  rw [perm P 3 [10,3,1,2] [10,3,2,1] (by decide),
    r3_9_3_2_2 P,
    r3_10_2_2_2 P,
    r3_10_3_2_1 P]
  ring

private theorem r0_6_4_2_1 :
    err P 0 [6,4,2,1] =
      9 * err P 0 [6,4,2] := by
  refine (one P 0 [6,4,2]).trans ?_
  change (9 : ℝ) * err P 0 [6,4,2] = _
  ring

private theorem r1_6_4_2_2 :
    err P 1 [6,4,2,2] =
      err P 0 [5,4,2,2] +
      err P 0 [6,3,2,2] +
      18 * err P 0 [6,4,2] := by
  rw [step₄ P 0 6 4 2 2]
  change err P 0 [5,4,2,2] + err P 0 [6,3,2,2] + err P 0 [6,4,1,2] + err P 0 [6,4,2,1] = _
  rw [perm P 0 [6,4,1,2] [6,4,2,1] (by decide),
    r0_6_4_2_1 P]
  ring

private theorem r0_7_4_1 :
    err P 0 [7,4,1] =
      8 * err P 0 [7,4] := by
  refine (one P 0 [7,4]).trans ?_
  change (8 : ℝ) * err P 0 [7,4] = _
  ring

private theorem r1_7_4_2 :
    err P 1 [7,4,2] =
      err P 0 [6,4,2] +
      err P 0 [7,3,2] +
      8 * err P 0 [7,4] := by
  rw [step₃ P 0 7 4 2]
  change err P 0 [6,4,2] + err P 0 [7,3,2] + err P 0 [7,4,1] = _
  rw [r0_7_4_1 P]

private theorem r1_7_4_2_1 :
    err P 1 [7,4,2,1] =
      10 * err P 0 [6,4,2] +
      10 * err P 0 [7,3,2] +
      80 * err P 0 [7,4] := by
  refine (one P 1 [7,4,2]).trans ?_
  change (10 : ℝ) * err P 1 [7,4,2] = _
  rw [r1_7_4_2 P]
  ring

private theorem r2_7_4_2_2 :
    err P 2 [7,4,2,2] =
      err P 0 [5,4,2,2] +
      2 * err P 0 [6,3,2,2] +
      38 * err P 0 [6,4,2] +
      err P 0 [7,2,2,2] +
      38 * err P 0 [7,3,2] +
      160 * err P 0 [7,4] := by
  rw [step₄ P 1 7 4 2 2]
  change err P 1 [6,4,2,2] + err P 1 [7,3,2,2] + err P 1 [7,4,1,2] + err P 1 [7,4,2,1] = _
  rw [perm P 1 [7,4,1,2] [7,4,2,1] (by decide),
    r1_6_4_2_2 P,
    r1_7_3_2_2 P,
    r1_7_4_2_1 P]
  ring

private theorem r1_8_4 :
    err P 1 [8,4] =
      err P 0 [7,4] +
      err P 0 [8,3] := by
  rw [step₂ P 0 8 4]
  change err P 0 [7,4] + err P 0 [8,3] = _
  ring

private theorem r1_8_4_1 :
    err P 1 [8,4,1] =
      9 * err P 0 [7,4] +
      9 * err P 0 [8,3] := by
  refine (one P 1 [8,4]).trans ?_
  change (9 : ℝ) * err P 1 [8,4] = _
  rw [r1_8_4 P]
  ring

private theorem r2_8_4_2 :
    err P 2 [8,4,2] =
      err P 0 [6,4,2] +
      2 * err P 0 [7,3,2] +
      17 * err P 0 [7,4] +
      err P 0 [8,2,2] +
      17 * err P 0 [8,3] := by
  rw [step₃ P 1 8 4 2]
  change err P 1 [7,4,2] + err P 1 [8,3,2] + err P 1 [8,4,1] = _
  rw [r1_7_4_2 P,
    r1_8_3_2 P,
    r1_8_4_1 P]
  ring

private theorem r2_8_4_2_1 :
    err P 2 [8,4,2,1] =
      11 * err P 0 [6,4,2] +
      22 * err P 0 [7,3,2] +
      187 * err P 0 [7,4] +
      11 * err P 0 [8,2,2] +
      187 * err P 0 [8,3] := by
  refine (one P 2 [8,4,2]).trans ?_
  change (11 : ℝ) * err P 2 [8,4,2] = _
  rw [r2_8_4_2 P]
  ring

private theorem r3_8_4_2_2 :
    err P 3 [8,4,2,2] =
      err P 0 [5,4,2,2] +
      3 * err P 0 [6,3,2,2] +
      60 * err P 0 [6,4,2] +
      3 * err P 0 [7,2,2,2] +
      120 * err P 0 [7,3,2] +
      534 * err P 0 [7,4] +
      69 * err P 0 [8,2,2] +
      534 * err P 0 [8,3] := by
  rw [step₄ P 2 8 4 2 2]
  change err P 2 [7,4,2,2] + err P 2 [8,3,2,2] + err P 2 [8,4,1,2] + err P 2 [8,4,2,1] = _
  rw [perm P 2 [8,4,1,2] [8,4,2,1] (by decide),
    r2_7_4_2_2 P,
    r2_8_3_2_2 P,
    r2_8_4_2_1 P]
  ring

private theorem r2_9_4 :
    err P 2 [9,4] =
      err P 0 [7,4] +
      2 * err P 0 [8,3] +
      err P 0 [9,2] := by
  rw [step₂ P 1 9 4]
  change err P 1 [8,4] + err P 1 [9,3] = _
  rw [r1_8_4 P,
    r1_9_3 P]
  ring

private theorem r2_9_4_1 :
    err P 2 [9,4,1] =
      10 * err P 0 [7,4] +
      20 * err P 0 [8,3] +
      10 * err P 0 [9,2] := by
  refine (one P 2 [9,4]).trans ?_
  change (10 : ℝ) * err P 2 [9,4] = _
  rw [r2_9_4 P]
  ring

private theorem r3_9_4_2 :
    err P 3 [9,4,2] =
      err P 0 [6,4,2] +
      3 * err P 0 [7,3,2] +
      27 * err P 0 [7,4] +
      3 * err P 0 [8,2,2] +
      54 * err P 0 [8,3] +
      35 * err P 0 [9,2] := by
  rw [step₃ P 2 9 4 2]
  change err P 2 [8,4,2] + err P 2 [9,3,2] + err P 2 [9,4,1] = _
  rw [r2_8_4_2 P,
    r2_9_3_2 P,
    r2_9_4_1 P]
  ring

private theorem r3_9_4_2_1 :
    err P 3 [9,4,2,1] =
      12 * err P 0 [6,4,2] +
      36 * err P 0 [7,3,2] +
      324 * err P 0 [7,4] +
      36 * err P 0 [8,2,2] +
      648 * err P 0 [8,3] +
      420 * err P 0 [9,2] := by
  refine (one P 3 [9,4,2]).trans ?_
  change (12 : ℝ) * err P 3 [9,4,2] = _
  rw [r3_9_4_2 P]
  ring

private theorem r4_9_4_2_2 :
    err P 4 [9,4,2,2] =
      err P 0 [5,4,2,2] +
      4 * err P 0 [6,3,2,2] +
      84 * err P 0 [6,4,2] +
      6 * err P 0 [7,2,2,2] +
      252 * err P 0 [7,3,2] +
      1182 * err P 0 [7,4] +
      289 * err P 0 [8,2,2] +
      2364 * err P 0 [8,3] +
      1870 * err P 0 [9,2] := by
  rw [step₄ P 3 9 4 2 2]
  change err P 3 [8,4,2,2] + err P 3 [9,3,2,2] + err P 3 [9,4,1,2] + err P 3 [9,4,2,1] = _
  rw [perm P 3 [9,4,1,2] [9,4,2,1] (by decide),
    r3_8_4_2_2 P,
    r3_9_3_2_2 P,
    r3_9_4_2_1 P]
  ring

private theorem r0_6_3_3_1 :
    err P 0 [6,3,3,1] =
      9 * err P 0 [6,3,3] := by
  refine (one P 0 [6,3,3]).trans ?_
  change (9 : ℝ) * err P 0 [6,3,3] = _
  ring

private theorem r1_6_3_3_2 :
    err P 1 [6,3,3,2] =
      err P 0 [5,3,3,2] +
      2 * err P 0 [6,3,2,2] +
      9 * err P 0 [6,3,3] := by
  rw [step₄ P 0 6 3 3 2]
  change err P 0 [5,3,3,2] + err P 0 [6,2,3,2] + err P 0 [6,3,2,2] + err P 0 [6,3,3,1] = _
  rw [perm P 0 [6,2,3,2] [6,3,2,2] (by decide),
    r0_6_3_3_1 P]
  ring

private theorem r1_7_3_3 :
    err P 1 [7,3,3] =
      err P 0 [6,3,3] +
      2 * err P 0 [7,3,2] := by
  rw [step₃ P 0 7 3 3]
  change err P 0 [6,3,3] + err P 0 [7,2,3] + err P 0 [7,3,2] = _
  rw [perm P 0 [7,2,3] [7,3,2] (by decide)]
  ring

private theorem r1_7_3_3_1 :
    err P 1 [7,3,3,1] =
      10 * err P 0 [6,3,3] +
      20 * err P 0 [7,3,2] := by
  refine (one P 1 [7,3,3]).trans ?_
  change (10 : ℝ) * err P 1 [7,3,3] = _
  rw [r1_7_3_3 P]
  ring

private theorem r2_7_3_3_2 :
    err P 2 [7,3,3,2] =
      err P 0 [5,3,3,2] +
      4 * err P 0 [6,3,2,2] +
      19 * err P 0 [6,3,3] +
      2 * err P 0 [7,2,2,2] +
      56 * err P 0 [7,3,2] := by
  rw [step₄ P 1 7 3 3 2]
  change err P 1 [6,3,3,2] + err P 1 [7,2,3,2] + err P 1 [7,3,2,2] + err P 1 [7,3,3,1] = _
  rw [perm P 1 [7,2,3,2] [7,3,2,2] (by decide),
    r1_6_3_3_2 P,
    r1_7_3_2_2 P,
    r1_7_3_3_1 P]
  ring

private theorem r2_8_3_3 :
    err P 2 [8,3,3] =
      err P 0 [6,3,3] +
      4 * err P 0 [7,3,2] +
      2 * err P 0 [8,2,2] +
      16 * err P 0 [8,3] := by
  rw [step₃ P 1 8 3 3]
  change err P 1 [7,3,3] + err P 1 [8,2,3] + err P 1 [8,3,2] = _
  rw [perm P 1 [8,2,3] [8,3,2] (by decide),
    r1_7_3_3 P,
    r1_8_3_2 P]
  ring

private theorem r2_8_3_3_1 :
    err P 2 [8,3,3,1] =
      11 * err P 0 [6,3,3] +
      44 * err P 0 [7,3,2] +
      22 * err P 0 [8,2,2] +
      176 * err P 0 [8,3] := by
  refine (one P 2 [8,3,3]).trans ?_
  change (11 : ℝ) * err P 2 [8,3,3] = _
  rw [r2_8_3_3 P]
  ring

private theorem r3_8_3_3_2 :
    err P 3 [8,3,3,2] =
      err P 0 [5,3,3,2] +
      6 * err P 0 [6,3,2,2] +
      30 * err P 0 [6,3,3] +
      6 * err P 0 [7,2,2,2] +
      176 * err P 0 [7,3,2] +
      116 * err P 0 [8,2,2] +
      496 * err P 0 [8,3] := by
  rw [step₄ P 2 8 3 3 2]
  change err P 2 [7,3,3,2] + err P 2 [8,2,3,2] + err P 2 [8,3,2,2] + err P 2 [8,3,3,1] = _
  rw [perm P 2 [8,2,3,2] [8,3,2,2] (by decide),
    r2_7_3_3_2 P,
    r2_8_3_2_2 P,
    r2_8_3_3_1 P]
  ring

private theorem r3_9_3_3 :
    err P 3 [9,3,3] =
      err P 0 [6,3,3] +
      6 * err P 0 [7,3,2] +
      6 * err P 0 [8,2,2] +
      50 * err P 0 [8,3] +
      50 * err P 0 [9,2] := by
  rw [step₃ P 2 9 3 3]
  change err P 2 [8,3,3] + err P 2 [9,2,3] + err P 2 [9,3,2] = _
  rw [perm P 2 [9,2,3] [9,3,2] (by decide),
    r2_8_3_3 P,
    r2_9_3_2 P]
  ring

private theorem r3_9_3_3_1 :
    err P 3 [9,3,3,1] =
      12 * err P 0 [6,3,3] +
      72 * err P 0 [7,3,2] +
      72 * err P 0 [8,2,2] +
      600 * err P 0 [8,3] +
      600 * err P 0 [9,2] := by
  refine (one P 3 [9,3,3]).trans ?_
  change (12 : ℝ) * err P 3 [9,3,3] = _
  rw [r3_9_3_3 P]
  ring

private theorem r4_9_3_3_2 :
    err P 4 [9,3,3,2] =
      err P 0 [5,3,3,2] +
      8 * err P 0 [6,3,2,2] +
      42 * err P 0 [6,3,3] +
      12 * err P 0 [7,2,2,2] +
      368 * err P 0 [7,3,2] +
      484 * err P 0 [8,2,2] +
      2164 * err P 0 [8,3] +
      2660 * err P 0 [9,2] := by
  rw [step₄ P 3 9 3 3 2]
  change err P 3 [8,3,3,2] + err P 3 [9,2,3,2] + err P 3 [9,3,2,2] + err P 3 [9,3,3,1] = _
  rw [perm P 3 [9,2,3,2] [9,3,2,2] (by decide),
    r3_8_3_3_2 P,
    r3_9_3_2_2 P,
    r3_9_3_3_1 P]
  ring

private theorem r0_5_5_2_1 :
    err P 0 [5,5,2,1] =
      9 * err P 0 [5,5,2] := by
  refine (one P 0 [5,5,2]).trans ?_
  change (9 : ℝ) * err P 0 [5,5,2] = _
  ring

private theorem r1_5_5_2_2 :
    err P 1 [5,5,2,2] =
      2 * err P 0 [5,4,2,2] +
      18 * err P 0 [5,5,2] := by
  rw [step₄ P 0 5 5 2 2]
  change err P 0 [4,5,2,2] + err P 0 [5,4,2,2] + err P 0 [5,5,1,2] + err P 0 [5,5,2,1] = _
  rw [perm P 0 [4,5,2,2] [5,4,2,2] (by decide),
    perm P 0 [5,5,1,2] [5,5,2,1] (by decide),
    r0_5_5_2_1 P]
  ring

private theorem r0_6_5_1 :
    err P 0 [6,5,1] =
      8 * err P 0 [6,5] := by
  refine (one P 0 [6,5]).trans ?_
  change (8 : ℝ) * err P 0 [6,5] = _
  ring

private theorem r1_6_5_2 :
    err P 1 [6,5,2] =
      err P 0 [5,5,2] +
      err P 0 [6,4,2] +
      8 * err P 0 [6,5] := by
  rw [step₃ P 0 6 5 2]
  change err P 0 [5,5,2] + err P 0 [6,4,2] + err P 0 [6,5,1] = _
  rw [r0_6_5_1 P]

private theorem r1_6_5_2_1 :
    err P 1 [6,5,2,1] =
      10 * err P 0 [5,5,2] +
      10 * err P 0 [6,4,2] +
      80 * err P 0 [6,5] := by
  refine (one P 1 [6,5,2]).trans ?_
  change (10 : ℝ) * err P 1 [6,5,2] = _
  rw [r1_6_5_2 P]
  ring

private theorem r2_6_5_2_2 :
    err P 2 [6,5,2,2] =
      3 * err P 0 [5,4,2,2] +
      38 * err P 0 [5,5,2] +
      err P 0 [6,3,2,2] +
      38 * err P 0 [6,4,2] +
      160 * err P 0 [6,5] := by
  rw [step₄ P 1 6 5 2 2]
  change err P 1 [5,5,2,2] + err P 1 [6,4,2,2] + err P 1 [6,5,1,2] + err P 1 [6,5,2,1] = _
  rw [perm P 1 [6,5,1,2] [6,5,2,1] (by decide),
    r1_5_5_2_2 P,
    r1_6_4_2_2 P,
    r1_6_5_2_1 P]
  ring

private theorem r1_7_5 :
    err P 1 [7,5] =
      err P 0 [6,5] +
      err P 0 [7,4] := by
  rw [step₂ P 0 7 5]
  change err P 0 [6,5] + err P 0 [7,4] = _
  ring

private theorem r1_7_5_1 :
    err P 1 [7,5,1] =
      9 * err P 0 [6,5] +
      9 * err P 0 [7,4] := by
  refine (one P 1 [7,5]).trans ?_
  change (9 : ℝ) * err P 1 [7,5] = _
  rw [r1_7_5 P]
  ring

private theorem r2_7_5_2 :
    err P 2 [7,5,2] =
      err P 0 [5,5,2] +
      2 * err P 0 [6,4,2] +
      17 * err P 0 [6,5] +
      err P 0 [7,3,2] +
      17 * err P 0 [7,4] := by
  rw [step₃ P 1 7 5 2]
  change err P 1 [6,5,2] + err P 1 [7,4,2] + err P 1 [7,5,1] = _
  rw [r1_6_5_2 P,
    r1_7_4_2 P,
    r1_7_5_1 P]
  ring

private theorem r2_7_5_2_1 :
    err P 2 [7,5,2,1] =
      11 * err P 0 [5,5,2] +
      22 * err P 0 [6,4,2] +
      187 * err P 0 [6,5] +
      11 * err P 0 [7,3,2] +
      187 * err P 0 [7,4] := by
  refine (one P 2 [7,5,2]).trans ?_
  change (11 : ℝ) * err P 2 [7,5,2] = _
  rw [r2_7_5_2 P]
  ring

private theorem r3_7_5_2_2 :
    err P 3 [7,5,2,2] =
      4 * err P 0 [5,4,2,2] +
      60 * err P 0 [5,5,2] +
      3 * err P 0 [6,3,2,2] +
      120 * err P 0 [6,4,2] +
      534 * err P 0 [6,5] +
      err P 0 [7,2,2,2] +
      60 * err P 0 [7,3,2] +
      534 * err P 0 [7,4] := by
  rw [step₄ P 2 7 5 2 2]
  change err P 2 [6,5,2,2] + err P 2 [7,4,2,2] + err P 2 [7,5,1,2] + err P 2 [7,5,2,1] = _
  rw [perm P 2 [7,5,1,2] [7,5,2,1] (by decide),
    r2_6_5_2_2 P,
    r2_7_4_2_2 P,
    r2_7_5_2_1 P]
  ring

private theorem r2_8_5 :
    err P 2 [8,5] =
      err P 0 [6,5] +
      2 * err P 0 [7,4] +
      err P 0 [8,3] := by
  rw [step₂ P 1 8 5]
  change err P 1 [7,5] + err P 1 [8,4] = _
  rw [r1_7_5 P,
    r1_8_4 P]
  ring

private theorem r2_8_5_1 :
    err P 2 [8,5,1] =
      10 * err P 0 [6,5] +
      20 * err P 0 [7,4] +
      10 * err P 0 [8,3] := by
  refine (one P 2 [8,5]).trans ?_
  change (10 : ℝ) * err P 2 [8,5] = _
  rw [r2_8_5 P]
  ring

private theorem r3_8_5_2 :
    err P 3 [8,5,2] =
      err P 0 [5,5,2] +
      3 * err P 0 [6,4,2] +
      27 * err P 0 [6,5] +
      3 * err P 0 [7,3,2] +
      54 * err P 0 [7,4] +
      err P 0 [8,2,2] +
      27 * err P 0 [8,3] := by
  rw [step₃ P 2 8 5 2]
  change err P 2 [7,5,2] + err P 2 [8,4,2] + err P 2 [8,5,1] = _
  rw [r2_7_5_2 P,
    r2_8_4_2 P,
    r2_8_5_1 P]
  ring

private theorem r3_8_5_2_1 :
    err P 3 [8,5,2,1] =
      12 * err P 0 [5,5,2] +
      36 * err P 0 [6,4,2] +
      324 * err P 0 [6,5] +
      36 * err P 0 [7,3,2] +
      648 * err P 0 [7,4] +
      12 * err P 0 [8,2,2] +
      324 * err P 0 [8,3] := by
  refine (one P 3 [8,5,2]).trans ?_
  change (12 : ℝ) * err P 3 [8,5,2] = _
  rw [r3_8_5_2 P]
  ring

private theorem r4_8_5_2_2 :
    err P 4 [8,5,2,2] =
      5 * err P 0 [5,4,2,2] +
      84 * err P 0 [5,5,2] +
      6 * err P 0 [6,3,2,2] +
      252 * err P 0 [6,4,2] +
      1182 * err P 0 [6,5] +
      4 * err P 0 [7,2,2,2] +
      252 * err P 0 [7,3,2] +
      2364 * err P 0 [7,4] +
      93 * err P 0 [8,2,2] +
      1182 * err P 0 [8,3] := by
  rw [step₄ P 3 8 5 2 2]
  change err P 3 [7,5,2,2] + err P 3 [8,4,2,2] + err P 3 [8,5,1,2] + err P 3 [8,5,2,1] = _
  rw [perm P 3 [8,5,1,2] [8,5,2,1] (by decide),
    r3_7_5_2_2 P,
    r3_8_4_2_2 P,
    r3_8_5_2_1 P]
  ring

private theorem r0_5_4_3_1 :
    err P 0 [5,4,3,1] =
      9 * err P 0 [5,4,3] := by
  refine (one P 0 [5,4,3]).trans ?_
  change (9 : ℝ) * err P 0 [5,4,3] = _
  ring

private theorem r1_5_4_3_2 :
    err P 1 [5,4,3,2] =
      err P 0 [4,4,3,2] +
      err P 0 [5,3,3,2] +
      err P 0 [5,4,2,2] +
      9 * err P 0 [5,4,3] := by
  rw [step₄ P 0 5 4 3 2]
  change err P 0 [4,4,3,2] + err P 0 [5,3,3,2] + err P 0 [5,4,2,2] + err P 0 [5,4,3,1] = _
  rw [r0_5_4_3_1 P]

private theorem r1_6_4_3 :
    err P 1 [6,4,3] =
      err P 0 [5,4,3] +
      err P 0 [6,3,3] +
      err P 0 [6,4,2] := by
  rw [step₃ P 0 6 4 3]
  change err P 0 [5,4,3] + err P 0 [6,3,3] + err P 0 [6,4,2] = _
  ring

private theorem r1_6_4_3_1 :
    err P 1 [6,4,3,1] =
      10 * err P 0 [5,4,3] +
      10 * err P 0 [6,3,3] +
      10 * err P 0 [6,4,2] := by
  refine (one P 1 [6,4,3]).trans ?_
  change (10 : ℝ) * err P 1 [6,4,3] = _
  rw [r1_6_4_3 P]
  ring

private theorem r2_6_4_3_2 :
    err P 2 [6,4,3,2] =
      err P 0 [4,4,3,2] +
      2 * err P 0 [5,3,3,2] +
      2 * err P 0 [5,4,2,2] +
      19 * err P 0 [5,4,3] +
      3 * err P 0 [6,3,2,2] +
      19 * err P 0 [6,3,3] +
      28 * err P 0 [6,4,2] := by
  rw [step₄ P 1 6 4 3 2]
  change err P 1 [5,4,3,2] + err P 1 [6,3,3,2] + err P 1 [6,4,2,2] + err P 1 [6,4,3,1] = _
  rw [r1_5_4_3_2 P,
    r1_6_3_3_2 P,
    r1_6_4_2_2 P,
    r1_6_4_3_1 P]
  ring

private theorem r2_7_4_3 :
    err P 2 [7,4,3] =
      err P 0 [5,4,3] +
      2 * err P 0 [6,3,3] +
      2 * err P 0 [6,4,2] +
      3 * err P 0 [7,3,2] +
      8 * err P 0 [7,4] := by
  rw [step₃ P 1 7 4 3]
  change err P 1 [6,4,3] + err P 1 [7,3,3] + err P 1 [7,4,2] = _
  rw [r1_6_4_3 P,
    r1_7_3_3 P,
    r1_7_4_2 P]
  ring

private theorem r2_7_4_3_1 :
    err P 2 [7,4,3,1] =
      11 * err P 0 [5,4,3] +
      22 * err P 0 [6,3,3] +
      22 * err P 0 [6,4,2] +
      33 * err P 0 [7,3,2] +
      88 * err P 0 [7,4] := by
  refine (one P 2 [7,4,3]).trans ?_
  change (11 : ℝ) * err P 2 [7,4,3] = _
  rw [r2_7_4_3 P]
  ring

private theorem r3_7_4_3_2 :
    err P 3 [7,4,3,2] =
      err P 0 [4,4,3,2] +
      3 * err P 0 [5,3,3,2] +
      3 * err P 0 [5,4,2,2] +
      30 * err P 0 [5,4,3] +
      9 * err P 0 [6,3,2,2] +
      60 * err P 0 [6,3,3] +
      88 * err P 0 [6,4,2] +
      3 * err P 0 [7,2,2,2] +
      127 * err P 0 [7,3,2] +
      248 * err P 0 [7,4] := by
  rw [step₄ P 2 7 4 3 2]
  change err P 2 [6,4,3,2] + err P 2 [7,3,3,2] + err P 2 [7,4,2,2] + err P 2 [7,4,3,1] = _
  rw [r2_6_4_3_2 P,
    r2_7_3_3_2 P,
    r2_7_4_2_2 P,
    r2_7_4_3_1 P]
  ring

private theorem r3_8_4_3 :
    err P 3 [8,4,3] =
      err P 0 [5,4,3] +
      3 * err P 0 [6,3,3] +
      3 * err P 0 [6,4,2] +
      9 * err P 0 [7,3,2] +
      25 * err P 0 [7,4] +
      3 * err P 0 [8,2,2] +
      33 * err P 0 [8,3] := by
  rw [step₃ P 2 8 4 3]
  change err P 2 [7,4,3] + err P 2 [8,3,3] + err P 2 [8,4,2] = _
  rw [r2_7_4_3 P,
    r2_8_3_3 P,
    r2_8_4_2 P]
  ring

private theorem r3_8_4_3_1 :
    err P 3 [8,4,3,1] =
      12 * err P 0 [5,4,3] +
      36 * err P 0 [6,3,3] +
      36 * err P 0 [6,4,2] +
      108 * err P 0 [7,3,2] +
      300 * err P 0 [7,4] +
      36 * err P 0 [8,2,2] +
      396 * err P 0 [8,3] := by
  refine (one P 3 [8,4,3]).trans ?_
  change (12 : ℝ) * err P 3 [8,4,3] = _
  rw [r3_8_4_3 P]
  ring

private theorem r4_8_4_3_2 :
    err P 4 [8,4,3,2] =
      err P 0 [4,4,3,2] +
      4 * err P 0 [5,3,3,2] +
      4 * err P 0 [5,4,2,2] +
      42 * err P 0 [5,4,3] +
      18 * err P 0 [6,3,2,2] +
      126 * err P 0 [6,3,3] +
      184 * err P 0 [6,4,2] +
      12 * err P 0 [7,2,2,2] +
      531 * err P 0 [7,3,2] +
      1082 * err P 0 [7,4] +
      221 * err P 0 [8,2,2] +
      1426 * err P 0 [8,3] := by
  rw [step₄ P 3 8 4 3 2]
  change err P 3 [7,4,3,2] + err P 3 [8,3,3,2] + err P 3 [8,4,2,2] + err P 3 [8,4,3,1] = _
  rw [r3_7_4_3_2 P,
    r3_8_3_3_2 P,
    r3_8_4_2_2 P,
    r3_8_4_3_1 P]
  ring

private theorem r1_5_3_3_3 :
    err P 1 [5,3,3,3] =
      err P 0 [4,3,3,3] +
      3 * err P 0 [5,3,3,2] := by
  rw [step₄ P 0 5 3 3 3]
  change err P 0 [4,3,3,3] + err P 0 [5,2,3,3] + err P 0 [5,3,2,3] + err P 0 [5,3,3,2] = _
  rw [perm P 0 [5,2,3,3] [5,3,3,2] (by decide),
    perm P 0 [5,3,2,3] [5,3,3,2] (by decide)]
  ring

private theorem r2_6_3_3_3 :
    err P 2 [6,3,3,3] =
      err P 0 [4,3,3,3] +
      6 * err P 0 [5,3,3,2] +
      6 * err P 0 [6,3,2,2] +
      27 * err P 0 [6,3,3] := by
  rw [step₄ P 1 6 3 3 3]
  change err P 1 [5,3,3,3] + err P 1 [6,2,3,3] + err P 1 [6,3,2,3] + err P 1 [6,3,3,2] = _
  rw [perm P 1 [6,2,3,3] [6,3,3,2] (by decide),
    perm P 1 [6,3,2,3] [6,3,3,2] (by decide),
    r1_5_3_3_3 P,
    r1_6_3_3_2 P]
  ring

private theorem r3_7_3_3_3 :
    err P 3 [7,3,3,3] =
      err P 0 [4,3,3,3] +
      9 * err P 0 [5,3,3,2] +
      18 * err P 0 [6,3,2,2] +
      84 * err P 0 [6,3,3] +
      6 * err P 0 [7,2,2,2] +
      168 * err P 0 [7,3,2] := by
  rw [step₄ P 2 7 3 3 3]
  change err P 2 [6,3,3,3] + err P 2 [7,2,3,3] + err P 2 [7,3,2,3] + err P 2 [7,3,3,2] = _
  rw [perm P 2 [7,2,3,3] [7,3,3,2] (by decide),
    perm P 2 [7,3,2,3] [7,3,3,2] (by decide),
    r2_6_3_3_3 P,
    r2_7_3_3_2 P]
  ring

private theorem r4_8_3_3_3 :
    err P 4 [8,3,3,3] =
      err P 0 [4,3,3,3] +
      12 * err P 0 [5,3,3,2] +
      36 * err P 0 [6,3,2,2] +
      174 * err P 0 [6,3,3] +
      24 * err P 0 [7,2,2,2] +
      696 * err P 0 [7,3,2] +
      348 * err P 0 [8,2,2] +
      1488 * err P 0 [8,3] := by
  rw [step₄ P 3 8 3 3 3]
  change err P 3 [7,3,3,3] + err P 3 [8,2,3,3] + err P 3 [8,3,2,3] + err P 3 [8,3,3,2] = _
  rw [perm P 3 [8,2,3,3] [8,3,3,2] (by decide),
    perm P 3 [8,3,2,3] [8,3,3,2] (by decide),
    r3_7_3_3_3 P,
    r3_8_3_3_2 P]
  ring

private theorem r1_6_6 :
    err P 1 [6,6] =
      2 * err P 0 [6,5] := by
  rw [step₂ P 0 6 6]
  change err P 0 [5,6] + err P 0 [6,5] = _
  rw [perm P 0 [5,6] [6,5] (by decide)]
  ring

private theorem r1_6_6_1 :
    err P 1 [6,6,1] =
      18 * err P 0 [6,5] := by
  refine (one P 1 [6,6]).trans ?_
  change (9 : ℝ) * err P 1 [6,6] = _
  rw [r1_6_6 P]
  ring

private theorem r2_6_6_2 :
    err P 2 [6,6,2] =
      2 * err P 0 [5,5,2] +
      2 * err P 0 [6,4,2] +
      34 * err P 0 [6,5] := by
  rw [step₃ P 1 6 6 2]
  change err P 1 [5,6,2] + err P 1 [6,5,2] + err P 1 [6,6,1] = _
  rw [perm P 1 [5,6,2] [6,5,2] (by decide),
    r1_6_5_2 P,
    r1_6_6_1 P]
  ring

private theorem r2_6_6_2_1 :
    err P 2 [6,6,2,1] =
      22 * err P 0 [5,5,2] +
      22 * err P 0 [6,4,2] +
      374 * err P 0 [6,5] := by
  refine (one P 2 [6,6,2]).trans ?_
  change (11 : ℝ) * err P 2 [6,6,2] = _
  rw [r2_6_6_2 P]
  ring

private theorem r3_6_6_2_2 :
    err P 3 [6,6,2,2] =
      6 * err P 0 [5,4,2,2] +
      120 * err P 0 [5,5,2] +
      2 * err P 0 [6,3,2,2] +
      120 * err P 0 [6,4,2] +
      1068 * err P 0 [6,5] := by
  rw [step₄ P 2 6 6 2 2]
  change err P 2 [5,6,2,2] + err P 2 [6,5,2,2] + err P 2 [6,6,1,2] + err P 2 [6,6,2,1] = _
  rw [perm P 2 [5,6,2,2] [6,5,2,2] (by decide),
    perm P 2 [6,6,1,2] [6,6,2,1] (by decide),
    r2_6_5_2_2 P,
    r2_6_6_2_1 P]
  ring

private theorem r2_7_6 :
    err P 2 [7,6] =
      3 * err P 0 [6,5] +
      err P 0 [7,4] := by
  rw [step₂ P 1 7 6]
  change err P 1 [6,6] + err P 1 [7,5] = _
  rw [r1_6_6 P,
    r1_7_5 P]
  ring

private theorem r2_7_6_1 :
    err P 2 [7,6,1] =
      30 * err P 0 [6,5] +
      10 * err P 0 [7,4] := by
  refine (one P 2 [7,6]).trans ?_
  change (10 : ℝ) * err P 2 [7,6] = _
  rw [r2_7_6 P]
  ring

private theorem r3_7_6_2 :
    err P 3 [7,6,2] =
      3 * err P 0 [5,5,2] +
      4 * err P 0 [6,4,2] +
      81 * err P 0 [6,5] +
      err P 0 [7,3,2] +
      27 * err P 0 [7,4] := by
  rw [step₃ P 2 7 6 2]
  change err P 2 [6,6,2] + err P 2 [7,5,2] + err P 2 [7,6,1] = _
  rw [r2_6_6_2 P,
    r2_7_5_2 P,
    r2_7_6_1 P]
  ring

private theorem r3_7_6_2_1 :
    err P 3 [7,6,2,1] =
      36 * err P 0 [5,5,2] +
      48 * err P 0 [6,4,2] +
      972 * err P 0 [6,5] +
      12 * err P 0 [7,3,2] +
      324 * err P 0 [7,4] := by
  refine (one P 3 [7,6,2]).trans ?_
  change (12 : ℝ) * err P 3 [7,6,2] = _
  rw [r3_7_6_2 P]
  ring

private theorem r4_7_6_2_2 :
    err P 4 [7,6,2,2] =
      10 * err P 0 [5,4,2,2] +
      252 * err P 0 [5,5,2] +
      5 * err P 0 [6,3,2,2] +
      336 * err P 0 [6,4,2] +
      3546 * err P 0 [6,5] +
      err P 0 [7,2,2,2] +
      84 * err P 0 [7,3,2] +
      1182 * err P 0 [7,4] := by
  rw [step₄ P 3 7 6 2 2]
  change err P 3 [6,6,2,2] + err P 3 [7,5,2,2] + err P 3 [7,6,1,2] + err P 3 [7,6,2,1] = _
  rw [perm P 3 [7,6,1,2] [7,6,2,1] (by decide),
    r3_6_6_2_2 P,
    r3_7_5_2_2 P,
    r3_7_6_2_1 P]
  ring

private theorem r1_5_5_3 :
    err P 1 [5,5,3] =
      2 * err P 0 [5,4,3] +
      err P 0 [5,5,2] := by
  rw [step₃ P 0 5 5 3]
  change err P 0 [4,5,3] + err P 0 [5,4,3] + err P 0 [5,5,2] = _
  rw [perm P 0 [4,5,3] [5,4,3] (by decide)]
  ring

private theorem r1_5_5_3_1 :
    err P 1 [5,5,3,1] =
      20 * err P 0 [5,4,3] +
      10 * err P 0 [5,5,2] := by
  refine (one P 1 [5,5,3]).trans ?_
  change (10 : ℝ) * err P 1 [5,5,3] = _
  rw [r1_5_5_3 P]
  ring

private theorem r2_5_5_3_2 :
    err P 2 [5,5,3,2] =
      2 * err P 0 [4,4,3,2] +
      2 * err P 0 [5,3,3,2] +
      4 * err P 0 [5,4,2,2] +
      38 * err P 0 [5,4,3] +
      28 * err P 0 [5,5,2] := by
  rw [step₄ P 1 5 5 3 2]
  change err P 1 [4,5,3,2] + err P 1 [5,4,3,2] + err P 1 [5,5,2,2] + err P 1 [5,5,3,1] = _
  rw [perm P 1 [4,5,3,2] [5,4,3,2] (by decide),
    r1_5_4_3_2 P,
    r1_5_5_2_2 P,
    r1_5_5_3_1 P]
  ring

private theorem r2_6_5_3 :
    err P 2 [6,5,3] =
      3 * err P 0 [5,4,3] +
      2 * err P 0 [5,5,2] +
      err P 0 [6,3,3] +
      2 * err P 0 [6,4,2] +
      8 * err P 0 [6,5] := by
  rw [step₃ P 1 6 5 3]
  change err P 1 [5,5,3] + err P 1 [6,4,3] + err P 1 [6,5,2] = _
  rw [r1_5_5_3 P,
    r1_6_4_3 P,
    r1_6_5_2 P]
  ring

private theorem r2_6_5_3_1 :
    err P 2 [6,5,3,1] =
      33 * err P 0 [5,4,3] +
      22 * err P 0 [5,5,2] +
      11 * err P 0 [6,3,3] +
      22 * err P 0 [6,4,2] +
      88 * err P 0 [6,5] := by
  refine (one P 2 [6,5,3]).trans ?_
  change (11 : ℝ) * err P 2 [6,5,3] = _
  rw [r2_6_5_3 P]
  ring

private theorem r3_6_5_3_2 :
    err P 3 [6,5,3,2] =
      3 * err P 0 [4,4,3,2] +
      4 * err P 0 [5,3,3,2] +
      9 * err P 0 [5,4,2,2] +
      90 * err P 0 [5,4,3] +
      88 * err P 0 [5,5,2] +
      4 * err P 0 [6,3,2,2] +
      30 * err P 0 [6,3,3] +
      88 * err P 0 [6,4,2] +
      248 * err P 0 [6,5] := by
  rw [step₄ P 2 6 5 3 2]
  change err P 2 [5,5,3,2] + err P 2 [6,4,3,2] + err P 2 [6,5,2,2] + err P 2 [6,5,3,1] = _
  rw [r2_5_5_3_2 P,
    r2_6_4_3_2 P,
    r2_6_5_2_2 P,
    r2_6_5_3_1 P]
  ring

private theorem r3_7_5_3 :
    err P 3 [7,5,3] =
      4 * err P 0 [5,4,3] +
      3 * err P 0 [5,5,2] +
      3 * err P 0 [6,3,3] +
      6 * err P 0 [6,4,2] +
      25 * err P 0 [6,5] +
      4 * err P 0 [7,3,2] +
      25 * err P 0 [7,4] := by
  rw [step₃ P 2 7 5 3]
  change err P 2 [6,5,3] + err P 2 [7,4,3] + err P 2 [7,5,2] = _
  rw [r2_6_5_3 P,
    r2_7_4_3 P,
    r2_7_5_2 P]
  ring

private theorem r3_7_5_3_1 :
    err P 3 [7,5,3,1] =
      48 * err P 0 [5,4,3] +
      36 * err P 0 [5,5,2] +
      36 * err P 0 [6,3,3] +
      72 * err P 0 [6,4,2] +
      300 * err P 0 [6,5] +
      48 * err P 0 [7,3,2] +
      300 * err P 0 [7,4] := by
  refine (one P 3 [7,5,3]).trans ?_
  change (12 : ℝ) * err P 3 [7,5,3] = _
  rw [r3_7_5_3 P]
  ring

private theorem r4_7_5_3_2 :
    err P 4 [7,5,3,2] =
      4 * err P 0 [4,4,3,2] +
      7 * err P 0 [5,3,3,2] +
      16 * err P 0 [5,4,2,2] +
      168 * err P 0 [5,4,3] +
      184 * err P 0 [5,5,2] +
      16 * err P 0 [6,3,2,2] +
      126 * err P 0 [6,3,3] +
      368 * err P 0 [6,4,2] +
      1082 * err P 0 [6,5] +
      4 * err P 0 [7,2,2,2] +
      235 * err P 0 [7,3,2] +
      1082 * err P 0 [7,4] := by
  rw [step₄ P 3 7 5 3 2]
  change err P 3 [6,5,3,2] + err P 3 [7,4,3,2] + err P 3 [7,5,2,2] + err P 3 [7,5,3,1] = _
  rw [r3_6_5_3_2 P,
    r3_7_4_3_2 P,
    r3_7_5_2_2 P,
    r3_7_5_3_1 P]
  ring

private theorem r0_4_4_4_1 :
    err P 0 [4,4,4,1] =
      9 * err P 0 [4,4,4] := by
  refine (one P 0 [4,4,4]).trans ?_
  change (9 : ℝ) * err P 0 [4,4,4] = _
  ring

private theorem r1_4_4_4_2 :
    err P 1 [4,4,4,2] =
      3 * err P 0 [4,4,3,2] +
      9 * err P 0 [4,4,4] := by
  rw [step₄ P 0 4 4 4 2]
  change err P 0 [3,4,4,2] + err P 0 [4,3,4,2] + err P 0 [4,4,3,2] + err P 0 [4,4,4,1] = _
  rw [perm P 0 [3,4,4,2] [4,4,3,2] (by decide),
    perm P 0 [4,3,4,2] [4,4,3,2] (by decide),
    r0_4_4_4_1 P]
  ring

private theorem r1_5_4_4 :
    err P 1 [5,4,4] =
      err P 0 [4,4,4] +
      2 * err P 0 [5,4,3] := by
  rw [step₃ P 0 5 4 4]
  change err P 0 [4,4,4] + err P 0 [5,3,4] + err P 0 [5,4,3] = _
  rw [perm P 0 [5,3,4] [5,4,3] (by decide)]
  ring

private theorem r1_5_4_4_1 :
    err P 1 [5,4,4,1] =
      10 * err P 0 [4,4,4] +
      20 * err P 0 [5,4,3] := by
  refine (one P 1 [5,4,4]).trans ?_
  change (10 : ℝ) * err P 1 [5,4,4] = _
  rw [r1_5_4_4 P]
  ring

private theorem r2_5_4_4_2 :
    err P 2 [5,4,4,2] =
      5 * err P 0 [4,4,3,2] +
      19 * err P 0 [4,4,4] +
      2 * err P 0 [5,3,3,2] +
      2 * err P 0 [5,4,2,2] +
      38 * err P 0 [5,4,3] := by
  rw [step₄ P 1 5 4 4 2]
  change err P 1 [4,4,4,2] + err P 1 [5,3,4,2] + err P 1 [5,4,3,2] + err P 1 [5,4,4,1] = _
  rw [perm P 1 [5,3,4,2] [5,4,3,2] (by decide),
    r1_4_4_4_2 P,
    r1_5_4_3_2 P,
    r1_5_4_4_1 P]
  ring

private theorem r2_6_4_4 :
    err P 2 [6,4,4] =
      err P 0 [4,4,4] +
      4 * err P 0 [5,4,3] +
      2 * err P 0 [6,3,3] +
      2 * err P 0 [6,4,2] := by
  rw [step₃ P 1 6 4 4]
  change err P 1 [5,4,4] + err P 1 [6,3,4] + err P 1 [6,4,3] = _
  rw [perm P 1 [6,3,4] [6,4,3] (by decide),
    r1_5_4_4 P,
    r1_6_4_3 P]
  ring

private theorem r2_6_4_4_1 :
    err P 2 [6,4,4,1] =
      11 * err P 0 [4,4,4] +
      44 * err P 0 [5,4,3] +
      22 * err P 0 [6,3,3] +
      22 * err P 0 [6,4,2] := by
  refine (one P 2 [6,4,4]).trans ?_
  change (11 : ℝ) * err P 2 [6,4,4] = _
  rw [r2_6_4_4 P]
  ring

private theorem r3_6_4_4_2 :
    err P 3 [6,4,4,2] =
      7 * err P 0 [4,4,3,2] +
      30 * err P 0 [4,4,4] +
      6 * err P 0 [5,3,3,2] +
      6 * err P 0 [5,4,2,2] +
      120 * err P 0 [5,4,3] +
      6 * err P 0 [6,3,2,2] +
      60 * err P 0 [6,3,3] +
      78 * err P 0 [6,4,2] := by
  rw [step₄ P 2 6 4 4 2]
  change err P 2 [5,4,4,2] + err P 2 [6,3,4,2] + err P 2 [6,4,3,2] + err P 2 [6,4,4,1] = _
  rw [perm P 2 [6,3,4,2] [6,4,3,2] (by decide),
    r2_5_4_4_2 P,
    r2_6_4_3_2 P,
    r2_6_4_4_1 P]
  ring

private theorem r3_7_4_4 :
    err P 3 [7,4,4] =
      err P 0 [4,4,4] +
      6 * err P 0 [5,4,3] +
      6 * err P 0 [6,3,3] +
      6 * err P 0 [6,4,2] +
      6 * err P 0 [7,3,2] +
      16 * err P 0 [7,4] := by
  rw [step₃ P 2 7 4 4]
  change err P 2 [6,4,4] + err P 2 [7,3,4] + err P 2 [7,4,3] = _
  rw [perm P 2 [7,3,4] [7,4,3] (by decide),
    r2_6_4_4 P,
    r2_7_4_3 P]
  ring

private theorem r3_7_4_4_1 :
    err P 3 [7,4,4,1] =
      12 * err P 0 [4,4,4] +
      72 * err P 0 [5,4,3] +
      72 * err P 0 [6,3,3] +
      72 * err P 0 [6,4,2] +
      72 * err P 0 [7,3,2] +
      192 * err P 0 [7,4] := by
  refine (one P 3 [7,4,4]).trans ?_
  change (12 : ℝ) * err P 3 [7,4,4] = _
  rw [r3_7_4_4 P]
  ring

private theorem r4_7_4_4_2 :
    err P 4 [7,4,4,2] =
      9 * err P 0 [4,4,3,2] +
      42 * err P 0 [4,4,4] +
      12 * err P 0 [5,3,3,2] +
      12 * err P 0 [5,4,2,2] +
      252 * err P 0 [5,4,3] +
      24 * err P 0 [6,3,2,2] +
      252 * err P 0 [6,3,3] +
      326 * err P 0 [6,4,2] +
      6 * err P 0 [7,2,2,2] +
      326 * err P 0 [7,3,2] +
      688 * err P 0 [7,4] := by
  rw [step₄ P 3 7 4 4 2]
  change err P 3 [6,4,4,2] + err P 3 [7,3,4,2] + err P 3 [7,4,3,2] + err P 3 [7,4,4,1] = _
  rw [perm P 3 [7,3,4,2] [7,4,3,2] (by decide),
    r3_6_4_4_2 P,
    r3_7_4_3_2 P,
    r3_7_4_4_1 P]
  ring

private theorem r1_4_4_3_3 :
    err P 1 [4,4,3,3] =
      2 * err P 0 [4,3,3,3] +
      2 * err P 0 [4,4,3,2] := by
  rw [step₄ P 0 4 4 3 3]
  change err P 0 [3,4,3,3] + err P 0 [4,3,3,3] + err P 0 [4,4,2,3] + err P 0 [4,4,3,2] = _
  rw [perm P 0 [3,4,3,3] [4,3,3,3] (by decide),
    perm P 0 [4,4,2,3] [4,4,3,2] (by decide)]
  ring

private theorem r2_5_4_3_3 :
    err P 2 [5,4,3,3] =
      3 * err P 0 [4,3,3,3] +
      4 * err P 0 [4,4,3,2] +
      5 * err P 0 [5,3,3,2] +
      2 * err P 0 [5,4,2,2] +
      18 * err P 0 [5,4,3] := by
  rw [step₄ P 1 5 4 3 3]
  change err P 1 [4,4,3,3] + err P 1 [5,3,3,3] + err P 1 [5,4,2,3] + err P 1 [5,4,3,2] = _
  rw [perm P 1 [5,4,2,3] [5,4,3,2] (by decide),
    r1_4_4_3_3 P,
    r1_5_3_3_3 P,
    r1_5_4_3_2 P]
  ring

private theorem r3_6_4_3_3 :
    err P 3 [6,4,3,3] =
      4 * err P 0 [4,3,3,3] +
      6 * err P 0 [4,4,3,2] +
      15 * err P 0 [5,3,3,2] +
      6 * err P 0 [5,4,2,2] +
      56 * err P 0 [5,4,3] +
      12 * err P 0 [6,3,2,2] +
      65 * err P 0 [6,3,3] +
      56 * err P 0 [6,4,2] := by
  rw [step₄ P 2 6 4 3 3]
  change err P 2 [5,4,3,3] + err P 2 [6,3,3,3] + err P 2 [6,4,2,3] + err P 2 [6,4,3,2] = _
  rw [perm P 2 [6,4,2,3] [6,4,3,2] (by decide),
    r2_5_4_3_3 P,
    r2_6_3_3_3 P,
    r2_6_4_3_2 P]
  ring

private theorem r4_7_4_3_3 :
    err P 4 [7,4,3,3] =
      5 * err P 0 [4,3,3,3] +
      8 * err P 0 [4,4,3,2] +
      30 * err P 0 [5,3,3,2] +
      12 * err P 0 [5,4,2,2] +
      116 * err P 0 [5,4,3] +
      48 * err P 0 [6,3,2,2] +
      269 * err P 0 [6,3,3] +
      232 * err P 0 [6,4,2] +
      12 * err P 0 [7,2,2,2] +
      422 * err P 0 [7,3,2] +
      496 * err P 0 [7,4] := by
  rw [step₄ P 3 7 4 3 3]
  change err P 3 [6,4,3,3] + err P 3 [7,3,3,3] + err P 3 [7,4,2,3] + err P 3 [7,4,3,2] = _
  rw [perm P 3 [7,4,2,3] [7,4,3,2] (by decide),
    r3_6_4_3_3 P,
    r3_7_3_3_3 P,
    r3_7_4_3_2 P]
  ring

private theorem r2_5_5_4 :
    err P 2 [5,5,4] =
      2 * err P 0 [4,4,4] +
      6 * err P 0 [5,4,3] +
      err P 0 [5,5,2] := by
  rw [step₃ P 1 5 5 4]
  change err P 1 [4,5,4] + err P 1 [5,4,4] + err P 1 [5,5,3] = _
  rw [perm P 1 [4,5,4] [5,4,4] (by decide),
    r1_5_4_4 P,
    r1_5_5_3 P]
  ring

private theorem r2_5_5_4_1 :
    err P 2 [5,5,4,1] =
      22 * err P 0 [4,4,4] +
      66 * err P 0 [5,4,3] +
      11 * err P 0 [5,5,2] := by
  refine (one P 2 [5,5,4]).trans ?_
  change (11 : ℝ) * err P 2 [5,5,4] = _
  rw [r2_5_5_4 P]
  ring

private theorem r3_5_5_4_2 :
    err P 3 [5,5,4,2] =
      12 * err P 0 [4,4,3,2] +
      60 * err P 0 [4,4,4] +
      6 * err P 0 [5,3,3,2] +
      8 * err P 0 [5,4,2,2] +
      180 * err P 0 [5,4,3] +
      39 * err P 0 [5,5,2] := by
  rw [step₄ P 2 5 5 4 2]
  change err P 2 [4,5,4,2] + err P 2 [5,4,4,2] + err P 2 [5,5,3,2] + err P 2 [5,5,4,1] = _
  rw [perm P 2 [4,5,4,2] [5,4,4,2] (by decide),
    r2_5_4_4_2 P,
    r2_5_5_3_2 P,
    r2_5_5_4_1 P]
  ring

private theorem r3_6_5_4 :
    err P 3 [6,5,4] =
      3 * err P 0 [4,4,4] +
      13 * err P 0 [5,4,3] +
      3 * err P 0 [5,5,2] +
      3 * err P 0 [6,3,3] +
      4 * err P 0 [6,4,2] +
      8 * err P 0 [6,5] := by
  rw [step₃ P 2 6 5 4]
  change err P 2 [5,5,4] + err P 2 [6,4,4] + err P 2 [6,5,3] = _
  rw [r2_5_5_4 P,
    r2_6_4_4 P,
    r2_6_5_3 P]
  ring

private theorem r3_6_5_4_1 :
    err P 3 [6,5,4,1] =
      36 * err P 0 [4,4,4] +
      156 * err P 0 [5,4,3] +
      36 * err P 0 [5,5,2] +
      36 * err P 0 [6,3,3] +
      48 * err P 0 [6,4,2] +
      96 * err P 0 [6,5] := by
  refine (one P 3 [6,5,4]).trans ?_
  change (12 : ℝ) * err P 3 [6,5,4] = _
  rw [r3_6_5_4 P]
  ring

private theorem r4_6_5_4_2 :
    err P 4 [6,5,4,2] =
      22 * err P 0 [4,4,3,2] +
      126 * err P 0 [4,4,4] +
      16 * err P 0 [5,3,3,2] +
      23 * err P 0 [5,4,2,2] +
      546 * err P 0 [5,4,3] +
      163 * err P 0 [5,5,2] +
      10 * err P 0 [6,3,2,2] +
      126 * err P 0 [6,3,3] +
      214 * err P 0 [6,4,2] +
      344 * err P 0 [6,5] := by
  rw [step₄ P 3 6 5 4 2]
  change err P 3 [5,5,4,2] + err P 3 [6,4,4,2] + err P 3 [6,5,3,2] + err P 3 [6,5,4,1] = _
  rw [r3_5_5_4_2 P,
    r3_6_4_4_2 P,
    r3_6_5_3_2 P,
    r3_6_5_4_1 P]
  ring

private theorem r3_5_5_3_3 :
    err P 3 [5,5,3,3] =
      6 * err P 0 [4,3,3,3] +
      12 * err P 0 [4,4,3,2] +
      14 * err P 0 [5,3,3,2] +
      12 * err P 0 [5,4,2,2] +
      112 * err P 0 [5,4,3] +
      56 * err P 0 [5,5,2] := by
  rw [step₄ P 2 5 5 3 3]
  change err P 2 [4,5,3,3] + err P 2 [5,4,3,3] + err P 2 [5,5,2,3] + err P 2 [5,5,3,2] = _
  rw [perm P 2 [4,5,3,3] [5,4,3,3] (by decide),
    perm P 2 [5,5,2,3] [5,5,3,2] (by decide),
    r2_5_4_3_3 P,
    r2_5_5_3_2 P]
  ring

private theorem r4_6_5_3_3 :
    err P 4 [6,5,3,3] =
      10 * err P 0 [4,3,3,3] +
      24 * err P 0 [4,4,3,2] +
      37 * err P 0 [5,3,3,2] +
      36 * err P 0 [5,4,2,2] +
      348 * err P 0 [5,4,3] +
      232 * err P 0 [5,5,2] +
      20 * err P 0 [6,3,2,2] +
      125 * err P 0 [6,3,3] +
      232 * err P 0 [6,4,2] +
      496 * err P 0 [6,5] := by
  rw [step₄ P 3 6 5 3 3]
  change err P 3 [5,5,3,3] + err P 3 [6,4,3,3] + err P 3 [6,5,2,3] + err P 3 [6,5,3,2] = _
  rw [perm P 3 [6,5,2,3] [6,5,3,2] (by decide),
    r3_5_5_3_3 P,
    r3_6_4_3_3 P,
    r3_6_5_3_2 P]
  ring

private theorem r2_4_4_4_3 :
    err P 2 [4,4,4,3] =
      6 * err P 0 [4,3,3,3] +
      9 * err P 0 [4,4,3,2] +
      9 * err P 0 [4,4,4] := by
  rw [step₄ P 1 4 4 4 3]
  change err P 1 [3,4,4,3] + err P 1 [4,3,4,3] + err P 1 [4,4,3,3] + err P 1 [4,4,4,2] = _
  rw [perm P 1 [3,4,4,3] [4,4,3,3] (by decide),
    perm P 1 [4,3,4,3] [4,4,3,3] (by decide),
    r1_4_4_3_3 P,
    r1_4_4_4_2 P]
  ring

private theorem r3_5_4_4_3 :
    err P 3 [5,4,4,3] =
      12 * err P 0 [4,3,3,3] +
      22 * err P 0 [4,4,3,2] +
      28 * err P 0 [4,4,4] +
      12 * err P 0 [5,3,3,2] +
      6 * err P 0 [5,4,2,2] +
      74 * err P 0 [5,4,3] := by
  rw [step₄ P 2 5 4 4 3]
  change err P 2 [4,4,4,3] + err P 2 [5,3,4,3] + err P 2 [5,4,3,3] + err P 2 [5,4,4,2] = _
  rw [perm P 2 [5,3,4,3] [5,4,3,3] (by decide),
    r2_4_4_4_3 P,
    r2_5_4_3_3 P,
    r2_5_4_4_2 P]
  ring

private theorem r4_6_4_4_3 :
    err P 4 [6,4,4,3] =
      20 * err P 0 [4,3,3,3] +
      41 * err P 0 [4,4,3,2] +
      58 * err P 0 [4,4,4] +
      48 * err P 0 [5,3,3,2] +
      24 * err P 0 [5,4,2,2] +
      306 * err P 0 [5,4,3] +
      30 * err P 0 [6,3,2,2] +
      190 * err P 0 [6,3,3] +
      190 * err P 0 [6,4,2] := by
  rw [step₄ P 3 6 4 4 3]
  change err P 3 [5,4,4,3] + err P 3 [6,3,4,3] + err P 3 [6,4,3,3] + err P 3 [6,4,4,2] = _
  rw [perm P 3 [6,3,4,3] [6,4,3,3] (by decide),
    r3_5_4_4_3 P,
    r3_6_4_3_3 P,
    r3_6_4_4_2 P]
  ring

private theorem r3_4_4_4_4 :
    err P 3 [4,4,4,4] =
      24 * err P 0 [4,3,3,3] +
      36 * err P 0 [4,4,3,2] +
      36 * err P 0 [4,4,4] := by
  rw [step₄ P 2 4 4 4 4]
  change err P 2 [3,4,4,4] + err P 2 [4,3,4,4] + err P 2 [4,4,3,4] + err P 2 [4,4,4,3] = _
  rw [perm P 2 [3,4,4,4] [4,4,4,3] (by decide),
    perm P 2 [4,3,4,4] [4,4,4,3] (by decide),
    perm P 2 [4,4,3,4] [4,4,4,3] (by decide),
    r2_4_4_4_3 P]
  ring

private theorem r4_5_4_4_4 :
    err P 4 [5,4,4,4] =
      60 * err P 0 [4,3,3,3] +
      102 * err P 0 [4,4,3,2] +
      120 * err P 0 [4,4,4] +
      36 * err P 0 [5,3,3,2] +
      18 * err P 0 [5,4,2,2] +
      222 * err P 0 [5,4,3] := by
  rw [step₄ P 3 5 4 4 4]
  change err P 3 [4,4,4,4] + err P 3 [5,3,4,4] + err P 3 [5,4,3,4] + err P 3 [5,4,4,3] = _
  rw [perm P 3 [5,3,4,4] [5,4,4,3] (by decide),
    perm P 3 [5,4,3,4] [5,4,4,3] (by decide),
    r3_4_4_4_4 P,
    r3_5_4_4_3 P]
  ring

theorem wide_loop :
    defect P 4 [0,0,0,0,10,3,2,2] =
      defect P 4 [6,3,2,2] +
      4 * defect P 4 [7,2,2,2] +
      84 * defect P 4 [7,3,2] +
      310 * defect P 4 [8,2,2] +
      1182 * defect P 4 [8,3] +
      4528 * defect P 4 [9,2] +
      8862 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,9,4,2,2] =
      defect P 4 [5,4,2,2] +
      4 * defect P 4 [6,3,2,2] +
      84 * defect P 4 [6,4,2] +
      6 * defect P 4 [7,2,2,2] +
      252 * defect P 4 [7,3,2] +
      1182 * defect P 4 [7,4] +
      289 * defect P 4 [8,2,2] +
      2364 * defect P 4 [8,3] +
      1870 * defect P 4 [9,2] ∧
    defect P 4 [0,0,0,0,9,3,3,2] =
      defect P 4 [5,3,3,2] +
      8 * defect P 4 [6,3,2,2] +
      42 * defect P 4 [6,3,3] +
      12 * defect P 4 [7,2,2,2] +
      368 * defect P 4 [7,3,2] +
      484 * defect P 4 [8,2,2] +
      2164 * defect P 4 [8,3] +
      2660 * defect P 4 [9,2] ∧
    defect P 4 [0,0,0,0,8,5,2,2] =
      5 * defect P 4 [5,4,2,2] +
      84 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,2,2] +
      252 * defect P 4 [6,4,2] +
      1182 * defect P 4 [6,5] +
      4 * defect P 4 [7,2,2,2] +
      252 * defect P 4 [7,3,2] +
      2364 * defect P 4 [7,4] +
      93 * defect P 4 [8,2,2] +
      1182 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,8,4,3,2] =
      defect P 4 [4,4,3,2] +
      4 * defect P 4 [5,3,3,2] +
      4 * defect P 4 [5,4,2,2] +
      42 * defect P 4 [5,4,3] +
      18 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      184 * defect P 4 [6,4,2] +
      12 * defect P 4 [7,2,2,2] +
      531 * defect P 4 [7,3,2] +
      1082 * defect P 4 [7,4] +
      221 * defect P 4 [8,2,2] +
      1426 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,8,3,3,3] =
      defect P 4 [4,3,3,3] +
      12 * defect P 4 [5,3,3,2] +
      36 * defect P 4 [6,3,2,2] +
      174 * defect P 4 [6,3,3] +
      24 * defect P 4 [7,2,2,2] +
      696 * defect P 4 [7,3,2] +
      348 * defect P 4 [8,2,2] +
      1488 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,7,6,2,2] =
      10 * defect P 4 [5,4,2,2] +
      252 * defect P 4 [5,5,2] +
      5 * defect P 4 [6,3,2,2] +
      336 * defect P 4 [6,4,2] +
      3546 * defect P 4 [6,5] +
      defect P 4 [7,2,2,2] +
      84 * defect P 4 [7,3,2] +
      1182 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,7,5,3,2] =
      4 * defect P 4 [4,4,3,2] +
      7 * defect P 4 [5,3,3,2] +
      16 * defect P 4 [5,4,2,2] +
      168 * defect P 4 [5,4,3] +
      184 * defect P 4 [5,5,2] +
      16 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      368 * defect P 4 [6,4,2] +
      1082 * defect P 4 [6,5] +
      4 * defect P 4 [7,2,2,2] +
      235 * defect P 4 [7,3,2] +
      1082 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,7,4,4,2] =
      9 * defect P 4 [4,4,3,2] +
      42 * defect P 4 [4,4,4] +
      12 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [5,4,2,2] +
      252 * defect P 4 [5,4,3] +
      24 * defect P 4 [6,3,2,2] +
      252 * defect P 4 [6,3,3] +
      326 * defect P 4 [6,4,2] +
      6 * defect P 4 [7,2,2,2] +
      326 * defect P 4 [7,3,2] +
      688 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,7,4,3,3] =
      5 * defect P 4 [4,3,3,3] +
      8 * defect P 4 [4,4,3,2] +
      30 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [5,4,2,2] +
      116 * defect P 4 [5,4,3] +
      48 * defect P 4 [6,3,2,2] +
      269 * defect P 4 [6,3,3] +
      232 * defect P 4 [6,4,2] +
      12 * defect P 4 [7,2,2,2] +
      422 * defect P 4 [7,3,2] +
      496 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,6,5,4,2] =
      22 * defect P 4 [4,4,3,2] +
      126 * defect P 4 [4,4,4] +
      16 * defect P 4 [5,3,3,2] +
      23 * defect P 4 [5,4,2,2] +
      546 * defect P 4 [5,4,3] +
      163 * defect P 4 [5,5,2] +
      10 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      214 * defect P 4 [6,4,2] +
      344 * defect P 4 [6,5] ∧
    defect P 4 [0,0,0,0,6,5,3,3] =
      10 * defect P 4 [4,3,3,3] +
      24 * defect P 4 [4,4,3,2] +
      37 * defect P 4 [5,3,3,2] +
      36 * defect P 4 [5,4,2,2] +
      348 * defect P 4 [5,4,3] +
      232 * defect P 4 [5,5,2] +
      20 * defect P 4 [6,3,2,2] +
      125 * defect P 4 [6,3,3] +
      232 * defect P 4 [6,4,2] +
      496 * defect P 4 [6,5] ∧
    defect P 4 [0,0,0,0,6,4,4,3] =
      20 * defect P 4 [4,3,3,3] +
      41 * defect P 4 [4,4,3,2] +
      58 * defect P 4 [4,4,4] +
      48 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [5,4,2,2] +
      306 * defect P 4 [5,4,3] +
      30 * defect P 4 [6,3,2,2] +
      190 * defect P 4 [6,3,3] +
      190 * defect P 4 [6,4,2] ∧
    defect P 4 [0,0,0,0,5,4,4,4] =
      60 * defect P 4 [4,3,3,3] +
      102 * defect P 4 [4,4,3,2] +
      120 * defect P 4 [4,4,4] +
      36 * defect P 4 [5,3,3,2] +
      18 * defect P 4 [5,4,2,2] +
      222 * defect P 4 [5,4,3] :=
  ⟨r4_10_3_2_2 P,
   r4_9_4_2_2 P,
   r4_9_3_3_2 P,
   r4_8_5_2_2 P,
   r4_8_4_3_2 P,
   r4_8_3_3_3 P,
   r4_7_6_2_2 P,
   r4_7_5_3_2 P,
   r4_7_4_4_2 P,
   r4_7_4_3_3 P,
   r4_6_5_4_2 P,
   r4_6_5_3_3 P,
   r4_6_4_4_3 P,
   r4_5_4_4_4 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
