import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Double string reductions for the separating terms of the five- and six-point tests. -/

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

private theorem step₅ (k : ℕ) (x y z w u : ℤ) :
    err P (k+1) [x,y,z,w,u] =
      err P k [x-1,y,z,w,u] +
      err P k [x,y-1,z,w,u] +
      err P k [x,y,z-1,w,u] +
      err P k [x,y,z,w-1,u] +
      err P k [x,y,z,w,u-1] := by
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

private theorem r1_5_5_3 :
    err P 1 [5,5,3] =
      2 * err P 0 [5,4,3] +
      err P 0 [5,5,2] := by
  rw [step₃ P 0 5 5 3]
  change err P 0 [4,5,3] + err P 0 [5,4,3] + err P 0 [5,5,2] = _
  rw [perm P 0 [4,5,3] [5,4,3] (by decide)]
  ring

private theorem r1_6_4_3 :
    err P 1 [6,4,3] =
      err P 0 [5,4,3] +
      err P 0 [6,3,3] +
      err P 0 [6,4,2] := by
  rw [step₃ P 0 6 4 3]
  change err P 0 [5,4,3] + err P 0 [6,3,3] + err P 0 [6,4,2] = _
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

private theorem r1_4_4_3_3 :
    err P 1 [4,4,3,3] =
      2 * err P 0 [4,3,3,3] +
      2 * err P 0 [4,4,3,2] := by
  rw [step₄ P 0 4 4 3 3]
  change err P 0 [3,4,3,3] + err P 0 [4,3,3,3] + err P 0 [4,4,2,3] + err P 0 [4,4,3,2] = _
  rw [perm P 0 [3,4,3,3] [4,3,3,3] (by decide),
    perm P 0 [4,4,2,3] [4,4,3,2] (by decide)]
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

private theorem r1_7_3_3 :
    err P 1 [7,3,3] =
      err P 0 [6,3,3] +
      2 * err P 0 [7,3,2] := by
  rw [step₃ P 0 7 3 3]
  change err P 0 [6,3,3] + err P 0 [7,2,3] + err P 0 [7,3,2] = _
  rw [perm P 0 [7,2,3] [7,3,2] (by decide)]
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

private theorem r1_3_3_3_3_3 :
    err P 1 [3,3,3,3,3] =
      5 * err P 0 [3,3,3,3,2] := by
  rw [step₅ P 0 3 3 3 3 3]
  change err P 0 [2,3,3,3,3] + err P 0 [3,2,3,3,3] + err P 0 [3,3,2,3,3] +
    err P 0 [3,3,3,2,3] + err P 0 [3,3,3,3,2] = _
  rw [perm P 0 [2,3,3,3,3] [3,3,3,3,2] (by decide),
    perm P 0 [3,2,3,3,3] [3,3,3,3,2] (by decide),
    perm P 0 [3,3,2,3,3] [3,3,3,3,2] (by decide),
    perm P 0 [3,3,3,2,3] [3,3,3,3,2] (by decide)]
  ring

private theorem r0_4_3_3_3_1 :
    err P 0 [4,3,3,3,1] =
      10 * err P 0 [4,3,3,3] := by
  refine (one P 0 [4,3,3,3]).trans ?_
  change (10 : ℝ) * err P 0 [4,3,3,3] = _
  ring

private theorem r1_4_3_3_3_2 :
    err P 1 [4,3,3,3,2] =
      err P 0 [3,3,3,3,2] +
      3 * err P 0 [4,3,3,2,2] +
      10 * err P 0 [4,3,3,3] := by
  rw [step₅ P 0 4 3 3 3 2]
  change err P 0 [3,3,3,3,2] + err P 0 [4,2,3,3,2] + err P 0 [4,3,2,3,2] +
    err P 0 [4,3,3,2,2] + err P 0 [4,3,3,3,1] = _
  rw [perm P 0 [4,2,3,3,2] [4,3,3,2,2] (by decide),
    perm P 0 [4,3,2,3,2] [4,3,3,2,2] (by decide),
    r0_4_3_3_3_1 P]
  ring

private theorem r2_4_3_3_3_3 :
    err P 2 [4,3,3,3,3] =
      9 * err P 0 [3,3,3,3,2] +
      12 * err P 0 [4,3,3,2,2] +
      40 * err P 0 [4,3,3,3] := by
  rw [step₅ P 1 4 3 3 3 3]
  change err P 1 [3,3,3,3,3] + err P 1 [4,2,3,3,3] + err P 1 [4,3,2,3,3] +
    err P 1 [4,3,3,2,3] + err P 1 [4,3,3,3,2] = _
  rw [perm P 1 [4,2,3,3,3] [4,3,3,3,2] (by decide),
    perm P 1 [4,3,2,3,3] [4,3,3,3,2] (by decide),
    perm P 1 [4,3,3,2,3] [4,3,3,3,2] (by decide),
    r1_3_3_3_3_3 P,
    r1_4_3_3_3_2 P]
  ring

theorem last_double :
    defect P 4 [0,0,7,5,2] =
      defect P 4 [5,5,2] +
      2 * defect P 4 [6,4,2] +
      17 * defect P 4 [6,5] +
      defect P 4 [7,3,2] +
      17 * defect P 4 [7,4] ∧
    defect P 4 [0,0,6,5,2,2] =
      3 * defect P 4 [5,4,2,2] +
      38 * defect P 4 [5,5,2] +
      defect P 4 [6,3,2,2] +
      38 * defect P 4 [6,4,2] +
      160 * defect P 4 [6,5] ∧
    defect P 4 [0,0,6,5,3] =
      3 * defect P 4 [5,4,3] +
      2 * defect P 4 [5,5,2] +
      defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      8 * defect P 4 [6,5] ∧
    defect P 4 [0,0,6,4,3,2] =
      defect P 4 [4,4,3,2] +
      2 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      19 * defect P 4 [5,4,3] +
      3 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      28 * defect P 4 [6,4,2] ∧
    defect P 4 [0,0,5,4,4,2] =
      5 * defect P 4 [4,4,3,2] +
      19 * defect P 4 [4,4,4] +
      2 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      38 * defect P 4 [5,4,3] ∧
    defect P 4 [0,0,5,4,3,3] =
      3 * defect P 4 [4,3,3,3] +
      4 * defect P 4 [4,4,3,2] +
      5 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      18 * defect P 4 [5,4,3] ∧
    defect P 4 [0,0,6,3,3,3] =
      defect P 4 [4,3,3,3] +
      6 * defect P 4 [5,3,3,2] +
      6 * defect P 4 [6,3,2,2] +
      27 * defect P 4 [6,3,3] ∧
    defect P 4 [0,0,6,4,4] =
      defect P 4 [4,4,4] +
      4 * defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] ∧
    defect P 4 [0,0,7,4,2,2] =
      defect P 4 [5,4,2,2] +
      2 * defect P 4 [6,3,2,2] +
      38 * defect P 4 [6,4,2] +
      defect P 4 [7,2,2,2] +
      38 * defect P 4 [7,3,2] +
      160 * defect P 4 [7,4] ∧
    defect P 4 [0,0,7,4,3] =
      defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      3 * defect P 4 [7,3,2] +
      8 * defect P 4 [7,4] ∧
    defect P 4 [0,0,7,3,3,2] =
      defect P 4 [5,3,3,2] +
      4 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      2 * defect P 4 [7,2,2,2] +
      56 * defect P 4 [7,3,2] ∧
    defect P 4 [0,0,8,3,2,2] =
      defect P 4 [6,3,2,2] +
      2 * defect P 4 [7,2,2,2] +
      38 * defect P 4 [7,3,2] +
      47 * defect P 4 [8,2,2] +
      160 * defect P 4 [8,3] ∧
    defect P 4 [0,0,8,3,3] =
      defect P 4 [6,3,3] +
      4 * defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      16 * defect P 4 [8,3] ∧
    defect P 4 [0,0,4,3,3,3,3] =
      9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3] :=
  ⟨r2_7_5_2 P,
   r2_6_5_2_2 P,
   r2_6_5_3 P,
   r2_6_4_3_2 P,
   r2_5_4_4_2 P,
   r2_5_4_3_3 P,
   r2_6_3_3_3 P,
   r2_6_4_4 P,
   r2_7_4_2_2 P,
   r2_7_4_3 P,
   r2_7_3_3_2 P,
   r2_8_3_2_2 P,
   r2_8_3_3 P,
   r2_4_3_3_3_3 P⟩

private theorem r1_8_4 :
    err P 1 [8,4] =
      err P 0 [7,4] +
      err P 0 [8,3] := by
  rw [step₂ P 0 8 4]
  change err P 0 [7,4] +
    err P 0 [8,3] = _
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
  change err P 1 [7,4,2] +
    err P 1 [8,3,2] +
    err P 1 [8,4,1] = _
  rw [r1_7_4_2 P,
    r1_8_3_2 P,
    r1_8_4_1 P]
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
  change err P 0 [8,2,2] +
    err P 0 [9,1,2] +
    err P 0 [9,2,1] = _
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
  change err P 1 [8,2,2,2] +
    err P 1 [9,1,2,2] +
    err P 1 [9,2,1,2] +
    err P 1 [9,2,2,1] = _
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
  change err P 0 [8,3] +
    err P 0 [9,2] = _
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
  change err P 1 [8,3,2] +
    err P 1 [9,2,2] +
    err P 1 [9,3,1] = _
  rw [r1_8_3_2 P,
    r1_9_2_2 P,
    r1_9_3_1 P]
  ring

theorem mixed_double :
    defect P 4 [0,0,8,4,2] =
      defect P 4 [6,4,2] +
      2 * defect P 4 [7,3,2] +
      17 * defect P 4 [7,4] +
      defect P 4 [8,2,2] +
      17 * defect P 4 [8,3] ∧
    defect P 4 [0,0,9,2,2,2] =
      defect P 4 [7,2,2,2] +
      57 * defect P 4 [8,2,2] +
      480 * defect P 4 [9,2] ∧
    defect P 4 [0,0,9,3,2] =
      defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      17 * defect P 4 [8,3] +
      25 * defect P 4 [9,2] :=
  ⟨r2_8_4_2 P,
   r2_9_2_2_2 P,
   r2_9_3_2 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
