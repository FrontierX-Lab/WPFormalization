import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Lower genus contributions of the sixteen quintic tests by four string reductions. -/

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

private theorem r1_5_4_4 :
    err P 1 [5,4,4] =
      err P 0 [4,4,4] +
      2 * err P 0 [5,4,3] := by
  rw [step₃ P 0 5 4 4]
  change err P 0 [4,4,4] + err P 0 [5,3,4] + err P 0 [5,4,3] = _
  rw [perm P 0 [5,3,4] [5,4,3] (by decide)]
  ring

private theorem r1_5_5_3 :
    err P 1 [5,5,3] =
      2 * err P 0 [5,4,3] +
      err P 0 [5,5,2] := by
  rw [step₃ P 0 5 5 3]
  change err P 0 [4,5,3] + err P 0 [5,4,3] + err P 0 [5,5,2] = _
  rw [perm P 0 [4,5,3] [5,4,3] (by decide)]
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

private theorem r3_5_5_5 :
    err P 3 [5,5,5] =
      6 * err P 0 [4,4,4] +
      18 * err P 0 [5,4,3] +
      3 * err P 0 [5,5,2] := by
  rw [step₃ P 2 5 5 5]
  change err P 2 [4,5,5] + err P 2 [5,4,5] + err P 2 [5,5,4] = _
  rw [perm P 2 [4,5,5] [5,5,4] (by decide),
    perm P 2 [5,4,5] [5,5,4] (by decide),
    r2_5_5_4 P]
  ring

private theorem r1_6_4_3 :
    err P 1 [6,4,3] =
      err P 0 [5,4,3] +
      err P 0 [6,3,3] +
      err P 0 [6,4,2] := by
  rw [step₃ P 0 6 4 3]
  change err P 0 [5,4,3] + err P 0 [6,3,3] + err P 0 [6,4,2] = _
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

private theorem r4_6_5_5 :
    err P 4 [6,5,5] =
      12 * err P 0 [4,4,4] +
      44 * err P 0 [5,4,3] +
      9 * err P 0 [5,5,2] +
      6 * err P 0 [6,3,3] +
      8 * err P 0 [6,4,2] +
      16 * err P 0 [6,5] := by
  rw [step₃ P 3 6 5 5]
  change err P 3 [5,5,5] + err P 3 [6,4,5] + err P 3 [6,5,4] = _
  rw [perm P 3 [6,4,5] [6,5,4] (by decide),
    r3_5_5_5 P,
    r3_6_5_4 P]
  ring

private theorem r1_7_3_3 :
    err P 1 [7,3,3] =
      err P 0 [6,3,3] +
      2 * err P 0 [7,3,2] := by
  rw [step₃ P 0 7 3 3]
  change err P 0 [6,3,3] + err P 0 [7,2,3] + err P 0 [7,3,2] = _
  rw [perm P 0 [7,2,3] [7,3,2] (by decide)]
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

private theorem r4_7_5_4 :
    err P 4 [7,5,4] =
      4 * err P 0 [4,4,4] +
      23 * err P 0 [5,4,3] +
      6 * err P 0 [5,5,2] +
      12 * err P 0 [6,3,3] +
      16 * err P 0 [6,4,2] +
      33 * err P 0 [6,5] +
      10 * err P 0 [7,3,2] +
      41 * err P 0 [7,4] := by
  rw [step₃ P 3 7 5 4]
  change err P 3 [6,5,4] + err P 3 [7,4,4] + err P 3 [7,5,3] = _
  rw [r3_6_5_4 P,
    r3_7_4_4 P,
    r3_7_5_3 P]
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

private theorem r3_6_6_3 :
    err P 3 [6,6,3] =
      6 * err P 0 [5,4,3] +
      6 * err P 0 [5,5,2] +
      2 * err P 0 [6,3,3] +
      6 * err P 0 [6,4,2] +
      50 * err P 0 [6,5] := by
  rw [step₃ P 2 6 6 3]
  change err P 2 [5,6,3] + err P 2 [6,5,3] + err P 2 [6,6,2] = _
  rw [perm P 2 [5,6,3] [6,5,3] (by decide),
    r2_6_5_3 P,
    r2_6_6_2 P]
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

private theorem r4_7_6_3 :
    err P 4 [7,6,3] =
      10 * err P 0 [5,4,3] +
      12 * err P 0 [5,5,2] +
      5 * err P 0 [6,3,3] +
      16 * err P 0 [6,4,2] +
      156 * err P 0 [6,5] +
      5 * err P 0 [7,3,2] +
      52 * err P 0 [7,4] := by
  rw [step₃ P 3 7 6 3]
  change err P 3 [6,6,3] + err P 3 [7,5,3] + err P 3 [7,6,2] = _
  rw [r3_6_6_3 P,
    r3_7_5_3 P,
    r3_7_6_2 P]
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

private theorem r4_8_4_4 :
    err P 4 [8,4,4] =
      err P 0 [4,4,4] +
      8 * err P 0 [5,4,3] +
      12 * err P 0 [6,3,3] +
      12 * err P 0 [6,4,2] +
      24 * err P 0 [7,3,2] +
      66 * err P 0 [7,4] +
      6 * err P 0 [8,2,2] +
      66 * err P 0 [8,3] := by
  rw [step₃ P 3 8 4 4]
  change err P 3 [7,4,4] + err P 3 [8,3,4] + err P 3 [8,4,3] = _
  rw [perm P 3 [8,3,4] [8,4,3] (by decide),
    r3_7_4_4 P,
    r3_8_4_3 P]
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

private theorem r4_8_5_3 :
    err P 4 [8,5,3] =
      5 * err P 0 [5,4,3] +
      4 * err P 0 [5,5,2] +
      6 * err P 0 [6,3,3] +
      12 * err P 0 [6,4,2] +
      52 * err P 0 [6,5] +
      16 * err P 0 [7,3,2] +
      104 * err P 0 [7,4] +
      4 * err P 0 [8,2,2] +
      60 * err P 0 [8,3] := by
  rw [step₃ P 3 8 5 3]
  change err P 3 [7,5,3] + err P 3 [8,4,3] + err P 3 [8,5,2] = _
  rw [r3_7_5_3 P,
    r3_8_4_3 P,
    r3_8_5_2 P]
  ring

private theorem r3_8_6 :
    err P 3 [8,6] =
      4 * err P 0 [6,5] +
      3 * err P 0 [7,4] +
      err P 0 [8,3] := by
  rw [step₂ P 2 8 6]
  change err P 2 [7,6] + err P 2 [8,5] = _
  rw [r2_7_6 P,
    r2_8_5 P]
  ring

private theorem r3_8_6_1 :
    err P 3 [8,6,1] =
      44 * err P 0 [6,5] +
      33 * err P 0 [7,4] +
      11 * err P 0 [8,3] := by
  refine (one P 3 [8,6]).trans ?_
  change (11 : ℝ) * err P 3 [8,6] = _
  rw [r3_8_6 P]
  ring

private theorem r4_8_6_2 :
    err P 4 [8,6,2] =
      4 * err P 0 [5,5,2] +
      7 * err P 0 [6,4,2] +
      152 * err P 0 [6,5] +
      4 * err P 0 [7,3,2] +
      114 * err P 0 [7,4] +
      err P 0 [8,2,2] +
      38 * err P 0 [8,3] := by
  rw [step₃ P 3 8 6 2]
  change err P 3 [7,6,2] + err P 3 [8,5,2] + err P 3 [8,6,1] = _
  rw [r3_7_6_2 P,
    r3_8_5_2 P,
    r3_8_6_1 P]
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

private theorem r4_9_4_3 :
    err P 4 [9,4,3] =
      err P 0 [5,4,3] +
      4 * err P 0 [6,3,3] +
      4 * err P 0 [6,4,2] +
      18 * err P 0 [7,3,2] +
      52 * err P 0 [7,4] +
      12 * err P 0 [8,2,2] +
      137 * err P 0 [8,3] +
      85 * err P 0 [9,2] := by
  rw [step₃ P 3 9 4 3]
  change err P 3 [8,4,3] + err P 3 [9,3,3] + err P 3 [9,4,2] = _
  rw [r3_8_4_3 P,
    r3_9_3_3 P,
    r3_9_4_2 P]
  ring

private theorem r3_9_5 :
    err P 3 [9,5] =
      err P 0 [6,5] +
      3 * err P 0 [7,4] +
      3 * err P 0 [8,3] +
      err P 0 [9,2] := by
  rw [step₂ P 2 9 5]
  change err P 2 [8,5] + err P 2 [9,4] = _
  rw [r2_8_5 P,
    r2_9_4 P]
  ring

private theorem r3_9_5_1 :
    err P 3 [9,5,1] =
      11 * err P 0 [6,5] +
      33 * err P 0 [7,4] +
      33 * err P 0 [8,3] +
      11 * err P 0 [9,2] := by
  refine (one P 3 [9,5]).trans ?_
  change (11 : ℝ) * err P 3 [9,5] = _
  rw [r3_9_5 P]
  ring

private theorem r4_9_5_2 :
    err P 4 [9,5,2] =
      err P 0 [5,5,2] +
      4 * err P 0 [6,4,2] +
      38 * err P 0 [6,5] +
      6 * err P 0 [7,3,2] +
      114 * err P 0 [7,4] +
      4 * err P 0 [8,2,2] +
      114 * err P 0 [8,3] +
      46 * err P 0 [9,2] := by
  rw [step₃ P 3 9 5 2]
  change err P 3 [8,5,2] + err P 3 [9,4,2] + err P 3 [9,5,1] = _
  rw [r3_8_5_2 P,
    r3_9_4_2 P,
    r3_9_5_1 P]
  ring

private theorem r4_9_6 :
    err P 4 [9,6] =
      5 * err P 0 [6,5] +
      6 * err P 0 [7,4] +
      4 * err P 0 [8,3] +
      err P 0 [9,2] := by
  rw [step₂ P 3 9 6]
  change err P 3 [8,6] + err P 3 [9,5] = _
  rw [r3_8_6 P,
    r3_9_5 P]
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

private theorem r4_10_3_3 :
    err P 4 [10,3,3] =
      err P 0 [6,3,3] +
      8 * err P 0 [7,3,2] +
      12 * err P 0 [8,2,2] +
      104 * err P 0 [8,3] +
      208 * err P 0 [9,2] +
      392 * err P 0 [10] := by
  rw [step₃ P 3 10 3 3]
  change err P 3 [9,3,3] + err P 3 [10,2,3] + err P 3 [10,3,2] = _
  rw [perm P 3 [10,2,3] [10,3,2] (by decide),
    r3_9_3_3 P,
    r3_10_3_2 P]
  ring

private theorem r3_10_4 :
    err P 3 [10,4] =
      err P 0 [7,4] +
      3 * err P 0 [8,3] +
      3 * err P 0 [9,2] +
      7 * err P 0 [10] := by
  rw [step₂ P 2 10 4]
  change err P 2 [9,4] + err P 2 [10,3] = _
  rw [r2_9_4 P,
    r2_10_3 P]
  ring

private theorem r3_10_4_1 :
    err P 3 [10,4,1] =
      11 * err P 0 [7,4] +
      33 * err P 0 [8,3] +
      33 * err P 0 [9,2] +
      77 * err P 0 [10] := by
  refine (one P 3 [10,4]).trans ?_
  change (11 : ℝ) * err P 3 [10,4] = _
  rw [r3_10_4 P]
  ring

private theorem r4_10_4_2 :
    err P 4 [10,4,2] =
      err P 0 [6,4,2] +
      4 * err P 0 [7,3,2] +
      38 * err P 0 [7,4] +
      6 * err P 0 [8,2,2] +
      114 * err P 0 [8,3] +
      147 * err P 0 [9,2] +
      273 * err P 0 [10] := by
  rw [step₃ P 3 10 4 2]
  change err P 3 [9,4,2] + err P 3 [10,3,2] + err P 3 [10,4,1] = _
  rw [r3_9_4_2 P,
    r3_10_3_2 P,
    r3_10_4_1 P]
  ring

private theorem r4_10_5 :
    err P 4 [10,5] =
      err P 0 [6,5] +
      4 * err P 0 [7,4] +
      6 * err P 0 [8,3] +
      4 * err P 0 [9,2] +
      7 * err P 0 [10] := by
  rw [step₂ P 3 10 5]
  change err P 3 [9,5] + err P 3 [10,4] = _
  rw [r3_9_5 P,
    r3_10_4 P]
  ring

private theorem r1_11 :
    err P 1 [11] =
      err P 0 [10] := by
  rw [step₁ P 0 11]
  change err P 0 [10] = _
  ring

private theorem r1_11_1 :
    err P 1 [11,1] =
      8 * err P 0 [10] := by
  refine (one P 1 [11]).trans ?_
  change (8 : ℝ) * err P 1 [11] = _
  rw [r1_11 P]

private theorem r2_11_2 :
    err P 2 [11,2] =
      err P 0 [9,2] +
      15 * err P 0 [10] := by
  rw [step₂ P 1 11 2]
  change err P 1 [10,2] + err P 1 [11,1] = _
  rw [r1_10_2 P,
    r1_11_1 P]
  ring

private theorem r2_11_2_1 :
    err P 2 [11,2,1] =
      10 * err P 0 [9,2] +
      150 * err P 0 [10] := by
  refine (one P 2 [11,2]).trans ?_
  change (10 : ℝ) * err P 2 [11,2] = _
  rw [r2_11_2 P]
  ring

private theorem r3_11_2_2 :
    err P 3 [11,2,2] =
      err P 0 [8,2,2] +
      54 * err P 0 [9,2] +
      426 * err P 0 [10] := by
  rw [step₃ P 2 11 2 2]
  change err P 2 [10,2,2] + err P 2 [11,1,2] + err P 2 [11,2,1] = _
  rw [perm P 2 [11,1,2] [11,2,1] (by decide),
    r2_10_2_2 P,
    r2_11_2_1 P]
  ring

private theorem r3_11_3 :
    err P 3 [11,3] =
      err P 0 [8,3] +
      3 * err P 0 [9,2] +
      22 * err P 0 [10] := by
  rw [step₂ P 2 11 3]
  change err P 2 [10,3] + err P 2 [11,2] = _
  rw [r2_10_3 P,
    r2_11_2 P]
  ring

private theorem r3_11_3_1 :
    err P 3 [11,3,1] =
      11 * err P 0 [8,3] +
      33 * err P 0 [9,2] +
      242 * err P 0 [10] := by
  refine (one P 3 [11,3]).trans ?_
  change (11 : ℝ) * err P 3 [11,3] = _
  rw [r3_11_3 P]
  ring

private theorem r4_11_3_2 :
    err P 4 [11,3,2] =
      err P 0 [7,3,2] +
      4 * err P 0 [8,2,2] +
      38 * err P 0 [8,3] +
      166 * err P 0 [9,2] +
      864 * err P 0 [10] := by
  rw [step₃ P 3 11 3 2]
  change err P 3 [10,3,2] + err P 3 [11,2,2] + err P 3 [11,3,1] = _
  rw [r3_10_3_2 P,
    r3_11_2_2 P,
    r3_11_3_1 P]
  ring

private theorem r4_11_4 :
    err P 4 [11,4] =
      err P 0 [7,4] +
      4 * err P 0 [8,3] +
      6 * err P 0 [9,2] +
      29 * err P 0 [10] := by
  rw [step₂ P 3 11 4]
  change err P 3 [10,4] + err P 3 [11,3] = _
  rw [r3_10_4 P,
    r3_11_3 P]
  ring

private theorem r2_12 :
    err P 2 [12] =
      err P 0 [10] := by
  rw [step₁ P 1 12]
  change err P 1 [11] = _
  rw [r1_11 P]

private theorem r2_12_1 :
    err P 2 [12,1] =
      9 * err P 0 [10] := by
  refine (one P 2 [12]).trans ?_
  change (9 : ℝ) * err P 2 [12] = _
  rw [r2_12 P]

private theorem r3_12_2 :
    err P 3 [12,2] =
      err P 0 [9,2] +
      24 * err P 0 [10] := by
  rw [step₂ P 2 12 2]
  change err P 2 [11,2] + err P 2 [12,1] = _
  rw [r2_11_2 P,
    r2_12_1 P]
  ring

private theorem r3_12_2_1 :
    err P 3 [12,2,1] =
      11 * err P 0 [9,2] +
      264 * err P 0 [10] := by
  refine (one P 3 [12,2]).trans ?_
  change (11 : ℝ) * err P 3 [12,2] = _
  rw [r3_12_2 P]
  ring

private theorem r4_12_2_2 :
    err P 4 [12,2,2] =
      err P 0 [8,2,2] +
      76 * err P 0 [9,2] +
      954 * err P 0 [10] := by
  rw [step₃ P 3 12 2 2]
  change err P 3 [11,2,2] + err P 3 [12,1,2] + err P 3 [12,2,1] = _
  rw [perm P 3 [12,1,2] [12,2,1] (by decide),
    r3_11_2_2 P,
    r3_12_2_1 P]
  ring

private theorem r4_12_3 :
    err P 4 [12,3] =
      err P 0 [8,3] +
      4 * err P 0 [9,2] +
      46 * err P 0 [10] := by
  rw [step₂ P 3 12 3]
  change err P 3 [11,3] + err P 3 [12,2] = _
  rw [r3_11_3 P,
    r3_12_2 P]
  ring

theorem loop_rows :
    defect P 4 [0,0,0,0,6,5,5] =
      12 * defect P 4 [4,4,4] +
      44 * defect P 4 [5,4,3] +
      9 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,3] +
      8 * defect P 4 [6,4,2] +
      16 * defect P 4 [6,5] ∧
    defect P 4 [0,0,0,0,7,5,4] =
      4 * defect P 4 [4,4,4] +
      23 * defect P 4 [5,4,3] +
      6 * defect P 4 [5,5,2] +
      12 * defect P 4 [6,3,3] +
      16 * defect P 4 [6,4,2] +
      33 * defect P 4 [6,5] +
      10 * defect P 4 [7,3,2] +
      41 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,7,6,3] =
      10 * defect P 4 [5,4,3] +
      12 * defect P 4 [5,5,2] +
      5 * defect P 4 [6,3,3] +
      16 * defect P 4 [6,4,2] +
      156 * defect P 4 [6,5] +
      5 * defect P 4 [7,3,2] +
      52 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,8,4,4] =
      defect P 4 [4,4,4] +
      8 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,3,3] +
      12 * defect P 4 [6,4,2] +
      24 * defect P 4 [7,3,2] +
      66 * defect P 4 [7,4] +
      6 * defect P 4 [8,2,2] +
      66 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,8,5,3] =
      5 * defect P 4 [5,4,3] +
      4 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,3] +
      12 * defect P 4 [6,4,2] +
      52 * defect P 4 [6,5] +
      16 * defect P 4 [7,3,2] +
      104 * defect P 4 [7,4] +
      4 * defect P 4 [8,2,2] +
      60 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,8,6,2] =
      4 * defect P 4 [5,5,2] +
      7 * defect P 4 [6,4,2] +
      152 * defect P 4 [6,5] +
      4 * defect P 4 [7,3,2] +
      114 * defect P 4 [7,4] +
      defect P 4 [8,2,2] +
      38 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,9,4,3] =
      defect P 4 [5,4,3] +
      4 * defect P 4 [6,3,3] +
      4 * defect P 4 [6,4,2] +
      18 * defect P 4 [7,3,2] +
      52 * defect P 4 [7,4] +
      12 * defect P 4 [8,2,2] +
      137 * defect P 4 [8,3] +
      85 * defect P 4 [9,2] ∧
    defect P 4 [0,0,0,0,9,5,2] =
      defect P 4 [5,5,2] +
      4 * defect P 4 [6,4,2] +
      38 * defect P 4 [6,5] +
      6 * defect P 4 [7,3,2] +
      114 * defect P 4 [7,4] +
      4 * defect P 4 [8,2,2] +
      114 * defect P 4 [8,3] +
      46 * defect P 4 [9,2] ∧
    defect P 4 [0,0,0,0,9,6] =
      5 * defect P 4 [6,5] +
      6 * defect P 4 [7,4] +
      4 * defect P 4 [8,3] +
      defect P 4 [9,2] ∧
    defect P 4 [0,0,0,0,10,3,3] =
      defect P 4 [6,3,3] +
      8 * defect P 4 [7,3,2] +
      12 * defect P 4 [8,2,2] +
      104 * defect P 4 [8,3] +
      208 * defect P 4 [9,2] +
      392 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,10,4,2] =
      defect P 4 [6,4,2] +
      4 * defect P 4 [7,3,2] +
      38 * defect P 4 [7,4] +
      6 * defect P 4 [8,2,2] +
      114 * defect P 4 [8,3] +
      147 * defect P 4 [9,2] +
      273 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,10,5] =
      defect P 4 [6,5] +
      4 * defect P 4 [7,4] +
      6 * defect P 4 [8,3] +
      4 * defect P 4 [9,2] +
      7 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,11,3,2] =
      defect P 4 [7,3,2] +
      4 * defect P 4 [8,2,2] +
      38 * defect P 4 [8,3] +
      166 * defect P 4 [9,2] +
      864 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,11,4] =
      defect P 4 [7,4] +
      4 * defect P 4 [8,3] +
      6 * defect P 4 [9,2] +
      29 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,12,2,2] =
      defect P 4 [8,2,2] +
      76 * defect P 4 [9,2] +
      954 * defect P 4 [10] ∧
    defect P 4 [0,0,0,0,12,3] =
      defect P 4 [8,3] +
      4 * defect P 4 [9,2] +
      46 * defect P 4 [10] :=
  ⟨r4_6_5_5 P,
   r4_7_5_4 P,
   r4_7_6_3 P,
   r4_8_4_4 P,
   r4_8_5_3 P,
   r4_8_6_2 P,
   r4_9_4_3 P,
   r4_9_5_2 P,
   r4_9_6 P,
   r4_10_3_3 P,
   r4_10_4_2 P,
   r4_10_5 P,
   r4_11_3_2 P,
   r4_11_4 P,
   r4_12_2_2 P,
   r4_12_3 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
