import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Genus-four loop reductions for the five- and six-point tests. -/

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

private theorem step₆ (k : ℕ) (x y z w u v : ℤ) :
    err P (k+1) [x,y,z,w,u,v] =
      err P k [x-1,y,z,w,u,v] +
      err P k [x,y-1,z,w,u,v] +
      err P k [x,y,z-1,w,u,v] +
      err P k [x,y,z,w-1,u,v] +
      err P k [x,y,z,w,u-1,v] +
      err P k [x,y,z,w,u,v-1] := by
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

private theorem r0_5_4_2_2_1 :
    err P 0 [5,4,2,2,1] =
      10 * err P 0 [5,4,2,2] := by
  refine (one P 0 [5,4,2,2]).trans ?_
  change (10 : ℝ) * err P 0 [5,4,2,2] = _
  ring

private theorem r1_5_4_2_2_2 :
    err P 1 [5,4,2,2,2] =
      err P 0 [4,4,2,2,2] +
      err P 0 [5,3,2,2,2] +
      30 * err P 0 [5,4,2,2] := by
  rw [step₅ P 0 5 4 2 2 2]
  change err P 0 [4,4,2,2,2] + err P 0 [5,3,2,2,2] + err P 0 [5,4,1,2,2] +
    err P 0 [5,4,2,1,2] + err P 0 [5,4,2,2,1] = _
  rw [perm P 0 [5,4,1,2,2] [5,4,2,2,1] (by decide),
    perm P 0 [5,4,2,1,2] [5,4,2,2,1] (by decide),
    r0_5_4_2_2_1 P]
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

private theorem r1_5_5_2_2_1 :
    err P 1 [5,5,2,2,1] =
      22 * err P 0 [5,4,2,2] +
      198 * err P 0 [5,5,2] := by
  refine (one P 1 [5,5,2,2]).trans ?_
  change (11 : ℝ) * err P 1 [5,5,2,2] = _
  rw [r1_5_5_2_2 P]
  ring

private theorem r2_5_5_2_2_2 :
    err P 2 [5,5,2,2,2] =
      2 * err P 0 [4,4,2,2,2] +
      2 * err P 0 [5,3,2,2,2] +
      126 * err P 0 [5,4,2,2] +
      594 * err P 0 [5,5,2] := by
  rw [step₅ P 1 5 5 2 2 2]
  change err P 1 [4,5,2,2,2] + err P 1 [5,4,2,2,2] + err P 1 [5,5,1,2,2] +
    err P 1 [5,5,2,1,2] + err P 1 [5,5,2,2,1] = _
  rw [perm P 1 [4,5,2,2,2] [5,4,2,2,2] (by decide),
    perm P 1 [5,5,1,2,2] [5,5,2,2,1] (by decide),
    perm P 1 [5,5,2,1,2] [5,5,2,2,1] (by decide),
    r1_5_4_2_2_2 P,
    r1_5_5_2_2_1 P]
  ring

private theorem r0_6_3_2_2_1 :
    err P 0 [6,3,2,2,1] =
      10 * err P 0 [6,3,2,2] := by
  refine (one P 0 [6,3,2,2]).trans ?_
  change (10 : ℝ) * err P 0 [6,3,2,2] = _
  ring

private theorem r1_6_3_2_2_2 :
    err P 1 [6,3,2,2,2] =
      err P 0 [5,3,2,2,2] +
      err P 0 [6,2,2,2,2] +
      30 * err P 0 [6,3,2,2] := by
  rw [step₅ P 0 6 3 2 2 2]
  change err P 0 [5,3,2,2,2] + err P 0 [6,2,2,2,2] + err P 0 [6,3,1,2,2] +
    err P 0 [6,3,2,1,2] + err P 0 [6,3,2,2,1] = _
  rw [perm P 0 [6,3,1,2,2] [6,3,2,2,1] (by decide),
    perm P 0 [6,3,2,1,2] [6,3,2,2,1] (by decide),
    r0_6_3_2_2_1 P]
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

private theorem r1_6_4_2_2_1 :
    err P 1 [6,4,2,2,1] =
      11 * err P 0 [5,4,2,2] +
      11 * err P 0 [6,3,2,2] +
      198 * err P 0 [6,4,2] := by
  refine (one P 1 [6,4,2,2]).trans ?_
  change (11 : ℝ) * err P 1 [6,4,2,2] = _
  rw [r1_6_4_2_2 P]
  ring

private theorem r2_6_4_2_2_2 :
    err P 2 [6,4,2,2,2] =
      err P 0 [4,4,2,2,2] +
      2 * err P 0 [5,3,2,2,2] +
      63 * err P 0 [5,4,2,2] +
      err P 0 [6,2,2,2,2] +
      63 * err P 0 [6,3,2,2] +
      594 * err P 0 [6,4,2] := by
  rw [step₅ P 1 6 4 2 2 2]
  change err P 1 [5,4,2,2,2] + err P 1 [6,3,2,2,2] + err P 1 [6,4,1,2,2] +
    err P 1 [6,4,2,1,2] + err P 1 [6,4,2,2,1] = _
  rw [perm P 1 [6,4,1,2,2] [6,4,2,2,1] (by decide),
    perm P 1 [6,4,2,1,2] [6,4,2,2,1] (by decide),
    r1_5_4_2_2_2 P,
    r1_6_3_2_2_2 P,
    r1_6_4_2_2_1 P]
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

private theorem r2_6_5_2_2_1 :
    err P 2 [6,5,2,2,1] =
      36 * err P 0 [5,4,2,2] +
      456 * err P 0 [5,5,2] +
      12 * err P 0 [6,3,2,2] +
      456 * err P 0 [6,4,2] +
      1920 * err P 0 [6,5] := by
  refine (one P 2 [6,5,2,2]).trans ?_
  change (12 : ℝ) * err P 2 [6,5,2,2] = _
  rw [r2_6_5_2_2 P]
  ring

private theorem r3_6_5_2_2_2 :
    err P 3 [6,5,2,2,2] =
      3 * err P 0 [4,4,2,2,2] +
      4 * err P 0 [5,3,2,2,2] +
      297 * err P 0 [5,4,2,2] +
      1962 * err P 0 [5,5,2] +
      err P 0 [6,2,2,2,2] +
      99 * err P 0 [6,3,2,2] +
      1962 * err P 0 [6,4,2] +
      5760 * err P 0 [6,5] := by
  rw [step₅ P 2 6 5 2 2 2]
  change err P 2 [5,5,2,2,2] + err P 2 [6,4,2,2,2] + err P 2 [6,5,1,2,2] +
    err P 2 [6,5,2,1,2] + err P 2 [6,5,2,2,1] = _
  rw [perm P 2 [6,5,1,2,2] [6,5,2,2,1] (by decide),
    perm P 2 [6,5,2,1,2] [6,5,2,2,1] (by decide),
    r2_5_5_2_2_2 P,
    r2_6_4_2_2_2 P,
    r2_6_5_2_2_1 P]
  ring

private theorem r0_7_2_2_2_1 :
    err P 0 [7,2,2,2,1] =
      10 * err P 0 [7,2,2,2] := by
  refine (one P 0 [7,2,2,2]).trans ?_
  change (10 : ℝ) * err P 0 [7,2,2,2] = _
  ring

private theorem r1_7_2_2_2_2 :
    err P 1 [7,2,2,2,2] =
      err P 0 [6,2,2,2,2] +
      40 * err P 0 [7,2,2,2] := by
  rw [step₅ P 0 7 2 2 2 2]
  change err P 0 [6,2,2,2,2] + err P 0 [7,1,2,2,2] + err P 0 [7,2,1,2,2] +
    err P 0 [7,2,2,1,2] + err P 0 [7,2,2,2,1] = _
  rw [perm P 0 [7,1,2,2,2] [7,2,2,2,1] (by decide),
    perm P 0 [7,2,1,2,2] [7,2,2,2,1] (by decide),
    perm P 0 [7,2,2,1,2] [7,2,2,2,1] (by decide),
    r0_7_2_2_2_1 P]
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

private theorem r1_7_3_2_2_1 :
    err P 1 [7,3,2,2,1] =
      11 * err P 0 [6,3,2,2] +
      11 * err P 0 [7,2,2,2] +
      198 * err P 0 [7,3,2] := by
  refine (one P 1 [7,3,2,2]).trans ?_
  change (11 : ℝ) * err P 1 [7,3,2,2] = _
  rw [r1_7_3_2_2 P]
  ring

private theorem r2_7_3_2_2_2 :
    err P 2 [7,3,2,2,2] =
      err P 0 [5,3,2,2,2] +
      2 * err P 0 [6,2,2,2,2] +
      63 * err P 0 [6,3,2,2] +
      73 * err P 0 [7,2,2,2] +
      594 * err P 0 [7,3,2] := by
  rw [step₅ P 1 7 3 2 2 2]
  change err P 1 [6,3,2,2,2] + err P 1 [7,2,2,2,2] + err P 1 [7,3,1,2,2] +
    err P 1 [7,3,2,1,2] + err P 1 [7,3,2,2,1] = _
  rw [perm P 1 [7,3,1,2,2] [7,3,2,2,1] (by decide),
    perm P 1 [7,3,2,1,2] [7,3,2,2,1] (by decide),
    r1_6_3_2_2_2 P,
    r1_7_2_2_2_2 P,
    r1_7_3_2_2_1 P]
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

private theorem r2_7_4_2_2_1 :
    err P 2 [7,4,2,2,1] =
      12 * err P 0 [5,4,2,2] +
      24 * err P 0 [6,3,2,2] +
      456 * err P 0 [6,4,2] +
      12 * err P 0 [7,2,2,2] +
      456 * err P 0 [7,3,2] +
      1920 * err P 0 [7,4] := by
  refine (one P 2 [7,4,2,2]).trans ?_
  change (12 : ℝ) * err P 2 [7,4,2,2] = _
  rw [r2_7_4_2_2 P]
  ring

private theorem r3_7_4_2_2_2 :
    err P 3 [7,4,2,2,2] =
      err P 0 [4,4,2,2,2] +
      3 * err P 0 [5,3,2,2,2] +
      99 * err P 0 [5,4,2,2] +
      3 * err P 0 [6,2,2,2,2] +
      198 * err P 0 [6,3,2,2] +
      1962 * err P 0 [6,4,2] +
      109 * err P 0 [7,2,2,2] +
      1962 * err P 0 [7,3,2] +
      5760 * err P 0 [7,4] := by
  rw [step₅ P 2 7 4 2 2 2]
  change err P 2 [6,4,2,2,2] + err P 2 [7,3,2,2,2] + err P 2 [7,4,1,2,2] +
    err P 2 [7,4,2,1,2] + err P 2 [7,4,2,2,1] = _
  rw [perm P 2 [7,4,1,2,2] [7,4,2,2,1] (by decide),
    perm P 2 [7,4,2,1,2] [7,4,2,2,1] (by decide),
    r2_6_4_2_2_2 P,
    r2_7_3_2_2_2 P,
    r2_7_4_2_2_1 P]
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

private theorem r3_7_5_2_2_1 :
    err P 3 [7,5,2,2,1] =
      52 * err P 0 [5,4,2,2] +
      780 * err P 0 [5,5,2] +
      39 * err P 0 [6,3,2,2] +
      1560 * err P 0 [6,4,2] +
      6942 * err P 0 [6,5] +
      13 * err P 0 [7,2,2,2] +
      780 * err P 0 [7,3,2] +
      6942 * err P 0 [7,4] := by
  refine (one P 3 [7,5,2,2]).trans ?_
  change (13 : ℝ) * err P 3 [7,5,2,2] = _
  rw [r3_7_5_2_2 P]
  ring

private theorem r4_7_5_2_2_2 :
    err P 4 [7,5,2,2,2] =
      4 * err P 0 [4,4,2,2,2] +
      7 * err P 0 [5,3,2,2,2] +
      552 * err P 0 [5,4,2,2] +
      4302 * err P 0 [5,5,2] +
      4 * err P 0 [6,2,2,2,2] +
      414 * err P 0 [6,3,2,2] +
      8604 * err P 0 [6,4,2] +
      26586 * err P 0 [6,5] +
      148 * err P 0 [7,2,2,2] +
      4302 * err P 0 [7,3,2] +
      26586 * err P 0 [7,4] := by
  rw [step₅ P 3 7 5 2 2 2]
  change err P 3 [6,5,2,2,2] + err P 3 [7,4,2,2,2] + err P 3 [7,5,1,2,2] +
    err P 3 [7,5,2,1,2] + err P 3 [7,5,2,2,1] = _
  rw [perm P 3 [7,5,1,2,2] [7,5,2,2,1] (by decide),
    perm P 3 [7,5,2,1,2] [7,5,2,2,1] (by decide),
    r3_6_5_2_2_2 P,
    r3_7_4_2_2_2 P,
    r3_7_5_2_2_1 P]
  ring

private theorem r0_4_4_3_2_1 :
    err P 0 [4,4,3,2,1] =
      10 * err P 0 [4,4,3,2] := by
  refine (one P 0 [4,4,3,2]).trans ?_
  change (10 : ℝ) * err P 0 [4,4,3,2] = _
  ring

private theorem r1_4_4_3_2_2 :
    err P 1 [4,4,3,2,2] =
      2 * err P 0 [4,3,3,2,2] +
      err P 0 [4,4,2,2,2] +
      20 * err P 0 [4,4,3,2] := by
  rw [step₅ P 0 4 4 3 2 2]
  change err P 0 [3,4,3,2,2] + err P 0 [4,3,3,2,2] + err P 0 [4,4,2,2,2] +
    err P 0 [4,4,3,1,2] + err P 0 [4,4,3,2,1] = _
  rw [perm P 0 [3,4,3,2,2] [4,3,3,2,2] (by decide),
    perm P 0 [4,4,3,1,2] [4,4,3,2,1] (by decide),
    r0_4_4_3_2_1 P]
  ring

private theorem r0_5_3_3_2_1 :
    err P 0 [5,3,3,2,1] =
      10 * err P 0 [5,3,3,2] := by
  refine (one P 0 [5,3,3,2]).trans ?_
  change (10 : ℝ) * err P 0 [5,3,3,2] = _
  ring

private theorem r1_5_3_3_2_2 :
    err P 1 [5,3,3,2,2] =
      err P 0 [4,3,3,2,2] +
      2 * err P 0 [5,3,2,2,2] +
      20 * err P 0 [5,3,3,2] := by
  rw [step₅ P 0 5 3 3 2 2]
  change err P 0 [4,3,3,2,2] + err P 0 [5,2,3,2,2] + err P 0 [5,3,2,2,2] +
    err P 0 [5,3,3,1,2] + err P 0 [5,3,3,2,1] = _
  rw [perm P 0 [5,2,3,2,2] [5,3,2,2,2] (by decide),
    perm P 0 [5,3,3,1,2] [5,3,3,2,1] (by decide),
    r0_5_3_3_2_1 P]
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

private theorem r1_5_4_3_2_1 :
    err P 1 [5,4,3,2,1] =
      11 * err P 0 [4,4,3,2] +
      11 * err P 0 [5,3,3,2] +
      11 * err P 0 [5,4,2,2] +
      99 * err P 0 [5,4,3] := by
  refine (one P 1 [5,4,3,2]).trans ?_
  change (11 : ℝ) * err P 1 [5,4,3,2] = _
  rw [r1_5_4_3_2 P]
  ring

private theorem r2_5_4_3_2_2 :
    err P 2 [5,4,3,2,2] =
      3 * err P 0 [4,3,3,2,2] +
      2 * err P 0 [4,4,2,2,2] +
      42 * err P 0 [4,4,3,2] +
      3 * err P 0 [5,3,2,2,2] +
      42 * err P 0 [5,3,3,2] +
      52 * err P 0 [5,4,2,2] +
      198 * err P 0 [5,4,3] := by
  rw [step₅ P 1 5 4 3 2 2]
  change err P 1 [4,4,3,2,2] + err P 1 [5,3,3,2,2] + err P 1 [5,4,2,2,2] +
    err P 1 [5,4,3,1,2] + err P 1 [5,4,3,2,1] = _
  rw [perm P 1 [5,4,3,1,2] [5,4,3,2,1] (by decide),
    r1_4_4_3_2_2 P,
    r1_5_3_3_2_2 P,
    r1_5_4_2_2_2 P,
    r1_5_4_3_2_1 P]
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

private theorem r2_5_5_3_2_1 :
    err P 2 [5,5,3,2,1] =
      24 * err P 0 [4,4,3,2] +
      24 * err P 0 [5,3,3,2] +
      48 * err P 0 [5,4,2,2] +
      456 * err P 0 [5,4,3] +
      336 * err P 0 [5,5,2] := by
  refine (one P 2 [5,5,3,2]).trans ?_
  change (12 : ℝ) * err P 2 [5,5,3,2] = _
  rw [r2_5_5_3_2 P]
  ring

private theorem r3_5_5_3_2_2 :
    err P 3 [5,5,3,2,2] =
      6 * err P 0 [4,3,3,2,2] +
      6 * err P 0 [4,4,2,2,2] +
      132 * err P 0 [4,4,3,2] +
      8 * err P 0 [5,3,2,2,2] +
      132 * err P 0 [5,3,3,2] +
      326 * err P 0 [5,4,2,2] +
      1308 * err P 0 [5,4,3] +
      1266 * err P 0 [5,5,2] := by
  rw [step₅ P 2 5 5 3 2 2]
  change err P 2 [4,5,3,2,2] + err P 2 [5,4,3,2,2] + err P 2 [5,5,2,2,2] +
    err P 2 [5,5,3,1,2] + err P 2 [5,5,3,2,1] = _
  rw [perm P 2 [4,5,3,2,2] [5,4,3,2,2] (by decide),
    perm P 2 [5,5,3,1,2] [5,5,3,2,1] (by decide),
    r2_5_4_3_2_2 P,
    r2_5_5_2_2_2 P,
    r2_5_5_3_2_1 P]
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

private theorem r1_6_3_3_2_1 :
    err P 1 [6,3,3,2,1] =
      11 * err P 0 [5,3,3,2] +
      22 * err P 0 [6,3,2,2] +
      99 * err P 0 [6,3,3] := by
  refine (one P 1 [6,3,3,2]).trans ?_
  change (11 : ℝ) * err P 1 [6,3,3,2] = _
  rw [r1_6_3_3_2 P]
  ring

private theorem r2_6_3_3_2_2 :
    err P 2 [6,3,3,2,2] =
      err P 0 [4,3,3,2,2] +
      4 * err P 0 [5,3,2,2,2] +
      42 * err P 0 [5,3,3,2] +
      2 * err P 0 [6,2,2,2,2] +
      104 * err P 0 [6,3,2,2] +
      198 * err P 0 [6,3,3] := by
  rw [step₅ P 1 6 3 3 2 2]
  change err P 1 [5,3,3,2,2] + err P 1 [6,2,3,2,2] + err P 1 [6,3,2,2,2] +
    err P 1 [6,3,3,1,2] + err P 1 [6,3,3,2,1] = _
  rw [perm P 1 [6,2,3,2,2] [6,3,2,2,2] (by decide),
    perm P 1 [6,3,3,1,2] [6,3,3,2,1] (by decide),
    r1_5_3_3_2_2 P,
    r1_6_3_2_2_2 P,
    r1_6_3_3_2_1 P]
  ring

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

private theorem r2_6_4_3_2_1 :
    err P 2 [6,4,3,2,1] =
      12 * err P 0 [4,4,3,2] +
      24 * err P 0 [5,3,3,2] +
      24 * err P 0 [5,4,2,2] +
      228 * err P 0 [5,4,3] +
      36 * err P 0 [6,3,2,2] +
      228 * err P 0 [6,3,3] +
      336 * err P 0 [6,4,2] := by
  refine (one P 2 [6,4,3,2]).trans ?_
  change (12 : ℝ) * err P 2 [6,4,3,2] = _
  rw [r2_6_4_3_2 P]
  ring

private theorem r3_6_4_3_2_2 :
    err P 3 [6,4,3,2,2] =
      4 * err P 0 [4,3,3,2,2] +
      3 * err P 0 [4,4,2,2,2] +
      66 * err P 0 [4,4,3,2] +
      9 * err P 0 [5,3,2,2,2] +
      132 * err P 0 [5,3,3,2] +
      163 * err P 0 [5,4,2,2] +
      654 * err P 0 [5,4,3] +
      3 * err P 0 [6,2,2,2,2] +
      239 * err P 0 [6,3,2,2] +
      654 * err P 0 [6,3,3] +
      1266 * err P 0 [6,4,2] := by
  rw [step₅ P 2 6 4 3 2 2]
  change err P 2 [5,4,3,2,2] + err P 2 [6,3,3,2,2] + err P 2 [6,4,2,2,2] +
    err P 2 [6,4,3,1,2] + err P 2 [6,4,3,2,1] = _
  rw [perm P 2 [6,4,3,1,2] [6,4,3,2,1] (by decide),
    r2_5_4_3_2_2 P,
    r2_6_3_3_2_2 P,
    r2_6_4_2_2_2 P,
    r2_6_4_3_2_1 P]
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

private theorem r3_6_5_3_2_1 :
    err P 3 [6,5,3,2,1] =
      39 * err P 0 [4,4,3,2] +
      52 * err P 0 [5,3,3,2] +
      117 * err P 0 [5,4,2,2] +
      1170 * err P 0 [5,4,3] +
      1144 * err P 0 [5,5,2] +
      52 * err P 0 [6,3,2,2] +
      390 * err P 0 [6,3,3] +
      1144 * err P 0 [6,4,2] +
      3224 * err P 0 [6,5] := by
  refine (one P 3 [6,5,3,2]).trans ?_
  change (13 : ℝ) * err P 3 [6,5,3,2] = _
  rw [r3_6_5_3_2 P]
  ring

private theorem r4_6_5_3_2_2 :
    err P 4 [6,5,3,2,2] =
      10 * err P 0 [4,3,3,2,2] +
      12 * err P 0 [4,4,2,2,2] +
      276 * err P 0 [4,4,3,2] +
      21 * err P 0 [5,3,2,2,2] +
      368 * err P 0 [5,3,3,2] +
      1020 * err P 0 [5,4,2,2] +
      4302 * err P 0 [5,4,3] +
      5516 * err P 0 [5,5,2] +
      4 * err P 0 [6,2,2,2,2] +
      442 * err P 0 [6,3,2,2] +
      1434 * err P 0 [6,3,3] +
      5516 * err P 0 [6,4,2] +
      12208 * err P 0 [6,5] := by
  rw [step₅ P 3 6 5 3 2 2]
  change err P 3 [5,5,3,2,2] + err P 3 [6,4,3,2,2] + err P 3 [6,5,2,2,2] +
    err P 3 [6,5,3,1,2] + err P 3 [6,5,3,2,1] = _
  rw [perm P 3 [6,5,3,1,2] [6,5,3,2,1] (by decide),
    r3_5_5_3_2_2 P,
    r3_6_4_3_2_2 P,
    r3_6_5_2_2_2 P,
    r3_6_5_3_2_1 P]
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

private theorem r1_4_4_3_3 :
    err P 1 [4,4,3,3] =
      2 * err P 0 [4,3,3,3] +
      2 * err P 0 [4,4,3,2] := by
  rw [step₄ P 0 4 4 3 3]
  change err P 0 [3,4,3,3] + err P 0 [4,3,3,3] + err P 0 [4,4,2,3] + err P 0 [4,4,3,2] = _
  rw [perm P 0 [3,4,3,3] [4,3,3,3] (by decide),
    perm P 0 [4,4,2,3] [4,4,3,2] (by decide)]
  ring

private theorem r1_4_4_3_3_1 :
    err P 1 [4,4,3,3,1] =
      22 * err P 0 [4,3,3,3] +
      22 * err P 0 [4,4,3,2] := by
  refine (one P 1 [4,4,3,3]).trans ?_
  change (11 : ℝ) * err P 1 [4,4,3,3] = _
  rw [r1_4_4_3_3 P]
  ring

private theorem r2_4_4_3_3_2 :
    err P 2 [4,4,3,3,2] =
      2 * err P 0 [3,3,3,3,2] +
      10 * err P 0 [4,3,3,2,2] +
      42 * err P 0 [4,3,3,3] +
      2 * err P 0 [4,4,2,2,2] +
      62 * err P 0 [4,4,3,2] := by
  rw [step₅ P 1 4 4 3 3 2]
  change err P 1 [3,4,3,3,2] + err P 1 [4,3,3,3,2] + err P 1 [4,4,2,3,2] +
    err P 1 [4,4,3,2,2] + err P 1 [4,4,3,3,1] = _
  rw [perm P 1 [3,4,3,3,2] [4,3,3,3,2] (by decide),
    perm P 1 [4,4,2,3,2] [4,4,3,2,2] (by decide),
    r1_4_3_3_3_2 P,
    r1_4_4_3_2_2 P,
    r1_4_4_3_3_1 P]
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

private theorem r1_5_3_3_3_1 :
    err P 1 [5,3,3,3,1] =
      11 * err P 0 [4,3,3,3] +
      33 * err P 0 [5,3,3,2] := by
  refine (one P 1 [5,3,3,3]).trans ?_
  change (11 : ℝ) * err P 1 [5,3,3,3] = _
  rw [r1_5_3_3_3 P]
  ring

private theorem r2_5_3_3_3_2 :
    err P 2 [5,3,3,3,2] =
      err P 0 [3,3,3,3,2] +
      6 * err P 0 [4,3,3,2,2] +
      21 * err P 0 [4,3,3,3] +
      6 * err P 0 [5,3,2,2,2] +
      93 * err P 0 [5,3,3,2] := by
  rw [step₅ P 1 5 3 3 3 2]
  change err P 1 [4,3,3,3,2] + err P 1 [5,2,3,3,2] + err P 1 [5,3,2,3,2] +
    err P 1 [5,3,3,2,2] + err P 1 [5,3,3,3,1] = _
  rw [perm P 1 [5,2,3,3,2] [5,3,3,2,2] (by decide),
    perm P 1 [5,3,2,3,2] [5,3,3,2,2] (by decide),
    r1_4_3_3_3_2 P,
    r1_5_3_3_2_2 P,
    r1_5_3_3_3_1 P]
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

private theorem r2_5_4_3_3_1 :
    err P 2 [5,4,3,3,1] =
      36 * err P 0 [4,3,3,3] +
      48 * err P 0 [4,4,3,2] +
      60 * err P 0 [5,3,3,2] +
      24 * err P 0 [5,4,2,2] +
      216 * err P 0 [5,4,3] := by
  refine (one P 2 [5,4,3,3]).trans ?_
  change (12 : ℝ) * err P 2 [5,4,3,3] = _
  rw [r2_5_4_3_3 P]
  ring

private theorem r3_5_4_3_3_2 :
    err P 3 [5,4,3,3,2] =
      3 * err P 0 [3,3,3,3,2] +
      22 * err P 0 [4,3,3,2,2] +
      99 * err P 0 [4,3,3,3] +
      6 * err P 0 [4,4,2,2,2] +
      194 * err P 0 [4,4,3,2] +
      12 * err P 0 [5,3,2,2,2] +
      237 * err P 0 [5,3,3,2] +
      128 * err P 0 [5,4,2,2] +
      612 * err P 0 [5,4,3] := by
  rw [step₅ P 2 5 4 3 3 2]
  change err P 2 [4,4,3,3,2] + err P 2 [5,3,3,3,2] + err P 2 [5,4,2,3,2] +
    err P 2 [5,4,3,2,2] + err P 2 [5,4,3,3,1] = _
  rw [perm P 2 [5,4,2,3,2] [5,4,3,2,2] (by decide),
    r2_4_4_3_3_2 P,
    r2_5_3_3_3_2 P,
    r2_5_4_3_2_2 P,
    r2_5_4_3_3_1 P]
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

private theorem r2_6_3_3_3_1 :
    err P 2 [6,3,3,3,1] =
      12 * err P 0 [4,3,3,3] +
      72 * err P 0 [5,3,3,2] +
      72 * err P 0 [6,3,2,2] +
      324 * err P 0 [6,3,3] := by
  refine (one P 2 [6,3,3,3]).trans ?_
  change (12 : ℝ) * err P 2 [6,3,3,3] = _
  rw [r2_6_3_3_3 P]
  ring

private theorem r3_6_3_3_3_2 :
    err P 3 [6,3,3,3,2] =
      err P 0 [3,3,3,3,2] +
      9 * err P 0 [4,3,3,2,2] +
      33 * err P 0 [4,3,3,3] +
      18 * err P 0 [5,3,2,2,2] +
      291 * err P 0 [5,3,3,2] +
      6 * err P 0 [6,2,2,2,2] +
      384 * err P 0 [6,3,2,2] +
      918 * err P 0 [6,3,3] := by
  rw [step₅ P 2 6 3 3 3 2]
  change err P 2 [5,3,3,3,2] + err P 2 [6,2,3,3,2] + err P 2 [6,3,2,3,2] +
    err P 2 [6,3,3,2,2] + err P 2 [6,3,3,3,1] = _
  rw [perm P 2 [6,2,3,3,2] [6,3,3,2,2] (by decide),
    perm P 2 [6,3,2,3,2] [6,3,3,2,2] (by decide),
    r2_5_3_3_3_2 P,
    r2_6_3_3_2_2 P,
    r2_6_3_3_3_1 P]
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

private theorem r3_6_4_3_3_1 :
    err P 3 [6,4,3,3,1] =
      52 * err P 0 [4,3,3,3] +
      78 * err P 0 [4,4,3,2] +
      195 * err P 0 [5,3,3,2] +
      78 * err P 0 [5,4,2,2] +
      728 * err P 0 [5,4,3] +
      156 * err P 0 [6,3,2,2] +
      845 * err P 0 [6,3,3] +
      728 * err P 0 [6,4,2] := by
  refine (one P 3 [6,4,3,3]).trans ?_
  change (13 : ℝ) * err P 3 [6,4,3,3] = _
  rw [r3_6_4_3_3 P]
  ring

private theorem r4_6_4_3_3_2 :
    err P 4 [6,4,3,3,2] =
      4 * err P 0 [3,3,3,3,2] +
      39 * err P 0 [4,3,3,2,2] +
      184 * err P 0 [4,3,3,3] +
      12 * err P 0 [4,4,2,2,2] +
      404 * err P 0 [4,4,3,2] +
      48 * err P 0 [5,3,2,2,2] +
      987 * err P 0 [5,3,3,2] +
      532 * err P 0 [5,4,2,2] +
      2648 * err P 0 [5,4,3] +
      12 * err P 0 [6,2,2,2,2] +
      1018 * err P 0 [6,3,2,2] +
      3071 * err P 0 [6,3,3] +
      3260 * err P 0 [6,4,2] := by
  rw [step₅ P 3 6 4 3 3 2]
  change err P 3 [5,4,3,3,2] + err P 3 [6,3,3,3,2] + err P 3 [6,4,2,3,2] +
    err P 3 [6,4,3,2,2] + err P 3 [6,4,3,3,1] = _
  rw [perm P 3 [6,4,2,3,2] [6,4,3,2,2] (by decide),
    r3_5_4_3_3_2 P,
    r3_6_3_3_3_2 P,
    r3_6_4_3_2_2 P,
    r3_6_4_3_3_1 P]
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

private theorem r1_4_4_4_2_1 :
    err P 1 [4,4,4,2,1] =
      33 * err P 0 [4,4,3,2] +
      99 * err P 0 [4,4,4] := by
  refine (one P 1 [4,4,4,2]).trans ?_
  change (11 : ℝ) * err P 1 [4,4,4,2] = _
  rw [r1_4_4_4_2 P]
  ring

private theorem r2_4_4_4_2_2 :
    err P 2 [4,4,4,2,2] =
      6 * err P 0 [4,3,3,2,2] +
      3 * err P 0 [4,4,2,2,2] +
      126 * err P 0 [4,4,3,2] +
      198 * err P 0 [4,4,4] := by
  rw [step₅ P 1 4 4 4 2 2]
  change err P 1 [3,4,4,2,2] + err P 1 [4,3,4,2,2] + err P 1 [4,4,3,2,2] +
    err P 1 [4,4,4,1,2] + err P 1 [4,4,4,2,1] = _
  rw [perm P 1 [3,4,4,2,2] [4,4,3,2,2] (by decide),
    perm P 1 [4,3,4,2,2] [4,4,3,2,2] (by decide),
    perm P 1 [4,4,4,1,2] [4,4,4,2,1] (by decide),
    r1_4_4_3_2_2 P,
    r1_4_4_4_2_1 P]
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

private theorem r2_4_4_4_3_1 :
    err P 2 [4,4,4,3,1] =
      72 * err P 0 [4,3,3,3] +
      108 * err P 0 [4,4,3,2] +
      108 * err P 0 [4,4,4] := by
  refine (one P 2 [4,4,4,3]).trans ?_
  change (12 : ℝ) * err P 2 [4,4,4,3] = _
  rw [r2_4_4_4_3 P]
  ring

private theorem r3_4_4_4_3_2 :
    err P 3 [4,4,4,3,2] =
      6 * err P 0 [3,3,3,3,2] +
      36 * err P 0 [4,3,3,2,2] +
      198 * err P 0 [4,3,3,3] +
      9 * err P 0 [4,4,2,2,2] +
      420 * err P 0 [4,4,3,2] +
      306 * err P 0 [4,4,4] := by
  rw [step₅ P 2 4 4 4 3 2]
  change err P 2 [3,4,4,3,2] + err P 2 [4,3,4,3,2] + err P 2 [4,4,3,3,2] +
    err P 2 [4,4,4,2,2] + err P 2 [4,4,4,3,1] = _
  rw [perm P 2 [3,4,4,3,2] [4,4,3,3,2] (by decide),
    perm P 2 [4,3,4,3,2] [4,4,3,3,2] (by decide),
    r2_4_4_3_3_2 P,
    r2_4_4_4_2_2 P,
    r2_4_4_4_3_1 P]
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

private theorem r2_5_4_4_2_1 :
    err P 2 [5,4,4,2,1] =
      60 * err P 0 [4,4,3,2] +
      228 * err P 0 [4,4,4] +
      24 * err P 0 [5,3,3,2] +
      24 * err P 0 [5,4,2,2] +
      456 * err P 0 [5,4,3] := by
  refine (one P 2 [5,4,4,2]).trans ?_
  change (12 : ℝ) * err P 2 [5,4,4,2] = _
  rw [r2_5_4_4_2 P]
  ring

private theorem r3_5_4_4_2_2 :
    err P 3 [5,4,4,2,2] =
      12 * err P 0 [4,3,3,2,2] +
      7 * err P 0 [4,4,2,2,2] +
      330 * err P 0 [4,4,3,2] +
      654 * err P 0 [4,4,4] +
      6 * err P 0 [5,3,2,2,2] +
      132 * err P 0 [5,3,3,2] +
      152 * err P 0 [5,4,2,2] +
      1308 * err P 0 [5,4,3] := by
  rw [step₅ P 2 5 4 4 2 2]
  change err P 2 [4,4,4,2,2] + err P 2 [5,3,4,2,2] + err P 2 [5,4,3,2,2] +
    err P 2 [5,4,4,1,2] + err P 2 [5,4,4,2,1] = _
  rw [perm P 2 [5,3,4,2,2] [5,4,3,2,2] (by decide),
    perm P 2 [5,4,4,1,2] [5,4,4,2,1] (by decide),
    r2_4_4_4_2_2 P,
    r2_5_4_3_2_2 P,
    r2_5_4_4_2_1 P]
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

private theorem r3_5_4_4_3_1 :
    err P 3 [5,4,4,3,1] =
      156 * err P 0 [4,3,3,3] +
      286 * err P 0 [4,4,3,2] +
      364 * err P 0 [4,4,4] +
      156 * err P 0 [5,3,3,2] +
      78 * err P 0 [5,4,2,2] +
      962 * err P 0 [5,4,3] := by
  refine (one P 3 [5,4,4,3]).trans ?_
  change (13 : ℝ) * err P 3 [5,4,4,3] = _
  rw [r3_5_4_4_3 P]
  ring

private theorem r4_5_4_4_3_2 :
    err P 4 [5,4,4,3,2] =
      12 * err P 0 [3,3,3,3,2] +
      92 * err P 0 [4,3,3,2,2] +
      552 * err P 0 [4,3,3,3] +
      28 * err P 0 [4,4,2,2,2] +
      1424 * err P 0 [4,4,3,2] +
      1324 * err P 0 [4,4,4] +
      30 * err P 0 [5,3,2,2,2] +
      762 * err P 0 [5,3,3,2] +
      486 * err P 0 [5,4,2,2] +
      3494 * err P 0 [5,4,3] := by
  rw [step₅ P 3 5 4 4 3 2]
  change err P 3 [4,4,4,3,2] + err P 3 [5,3,4,3,2] + err P 3 [5,4,3,3,2] +
    err P 3 [5,4,4,2,2] + err P 3 [5,4,4,3,1] = _
  rw [perm P 3 [5,3,4,3,2] [5,4,3,3,2] (by decide),
    r3_4_4_4_3_2 P,
    r3_5_4_3_3_2 P,
    r3_5_4_4_2_2 P,
    r3_5_4_4_3_1 P]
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

private theorem r3_4_4_3_3_3 :
    err P 3 [4,4,3,3,3] =
      24 * err P 0 [3,3,3,3,2] +
      54 * err P 0 [4,3,3,2,2] +
      206 * err P 0 [4,3,3,3] +
      6 * err P 0 [4,4,2,2,2] +
      186 * err P 0 [4,4,3,2] := by
  rw [step₅ P 2 4 4 3 3 3]
  change err P 2 [3,4,3,3,3] + err P 2 [4,3,3,3,3] + err P 2 [4,4,2,3,3] +
    err P 2 [4,4,3,2,3] + err P 2 [4,4,3,3,2] = _
  rw [perm P 2 [3,4,3,3,3] [4,3,3,3,3] (by decide),
    perm P 2 [4,4,2,3,3] [4,4,3,3,2] (by decide),
    perm P 2 [4,4,3,2,3] [4,4,3,3,2] (by decide),
    r2_4_3_3_3_3 P,
    r2_4_4_3_3_2 P]
  ring

private theorem r3_5_3_3_3_3 :
    err P 3 [5,3,3,3,3] =
      13 * err P 0 [3,3,3,3,2] +
      36 * err P 0 [4,3,3,2,2] +
      124 * err P 0 [4,3,3,3] +
      24 * err P 0 [5,3,2,2,2] +
      372 * err P 0 [5,3,3,2] := by
  rw [step₅ P 2 5 3 3 3 3]
  change err P 2 [4,3,3,3,3] + err P 2 [5,2,3,3,3] + err P 2 [5,3,2,3,3] +
    err P 2 [5,3,3,2,3] + err P 2 [5,3,3,3,2] = _
  rw [perm P 2 [5,2,3,3,3] [5,3,3,3,2] (by decide),
    perm P 2 [5,3,2,3,3] [5,3,3,3,2] (by decide),
    perm P 2 [5,3,3,2,3] [5,3,3,3,2] (by decide),
    r2_4_3_3_3_3 P,
    r2_5_3_3_3_2 P]
  ring

private theorem r4_5_4_3_3_3 :
    err P 4 [5,4,3,3,3] =
      46 * err P 0 [3,3,3,3,2] +
      156 * err P 0 [4,3,3,2,2] +
      627 * err P 0 [4,3,3,3] +
      24 * err P 0 [4,4,2,2,2] +
      768 * err P 0 [4,4,3,2] +
      60 * err P 0 [5,3,2,2,2] +
      1083 * err P 0 [5,3,3,2] +
      384 * err P 0 [5,4,2,2] +
      1836 * err P 0 [5,4,3] := by
  rw [step₅ P 3 5 4 3 3 3]
  change err P 3 [4,4,3,3,3] + err P 3 [5,3,3,3,3] + err P 3 [5,4,2,3,3] +
    err P 3 [5,4,3,2,3] + err P 3 [5,4,3,3,2] = _
  rw [perm P 3 [5,4,2,3,3] [5,4,3,3,2] (by decide),
    perm P 3 [5,4,3,2,3] [5,4,3,3,2] (by decide),
    r3_4_4_3_3_3 P,
    r3_5_3_3_3_3 P,
    r3_5_4_3_3_2 P]
  ring

private theorem r4_6_3_3_3_3 :
    err P 4 [6,3,3,3,3] =
      17 * err P 0 [3,3,3,3,2] +
      72 * err P 0 [4,3,3,2,2] +
      256 * err P 0 [4,3,3,3] +
      96 * err P 0 [5,3,2,2,2] +
      1536 * err P 0 [5,3,3,2] +
      24 * err P 0 [6,2,2,2,2] +
      1536 * err P 0 [6,3,2,2] +
      3672 * err P 0 [6,3,3] := by
  rw [step₅ P 3 6 3 3 3 3]
  change err P 3 [5,3,3,3,3] + err P 3 [6,2,3,3,3] + err P 3 [6,3,2,3,3] +
    err P 3 [6,3,3,2,3] + err P 3 [6,3,3,3,2] = _
  rw [perm P 3 [6,2,3,3,3] [6,3,3,3,2] (by decide),
    perm P 3 [6,3,2,3,3] [6,3,3,3,2] (by decide),
    perm P 3 [6,3,3,2,3] [6,3,3,3,2] (by decide),
    r3_5_3_3_3_3 P,
    r3_6_3_3_3_2 P]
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

private theorem r3_6_4_4_2_1 :
    err P 3 [6,4,4,2,1] =
      91 * err P 0 [4,4,3,2] +
      390 * err P 0 [4,4,4] +
      78 * err P 0 [5,3,3,2] +
      78 * err P 0 [5,4,2,2] +
      1560 * err P 0 [5,4,3] +
      78 * err P 0 [6,3,2,2] +
      780 * err P 0 [6,3,3] +
      1014 * err P 0 [6,4,2] := by
  refine (one P 3 [6,4,4,2]).trans ?_
  change (13 : ℝ) * err P 3 [6,4,4,2] = _
  rw [r3_6_4_4_2 P]
  ring

private theorem r4_6_4_4_2_2 :
    err P 4 [6,4,4,2,2] =
      20 * err P 0 [4,3,3,2,2] +
      13 * err P 0 [4,4,2,2,2] +
      644 * err P 0 [4,4,3,2] +
      1434 * err P 0 [4,4,4] +
      24 * err P 0 [5,3,2,2,2] +
      552 * err P 0 [5,3,3,2] +
      634 * err P 0 [5,4,2,2] +
      5736 * err P 0 [5,4,3] +
      6 * err P 0 [6,2,2,2,2] +
      634 * err P 0 [6,3,2,2] +
      2868 * err P 0 [6,3,3] +
      4560 * err P 0 [6,4,2] := by
  rw [step₅ P 3 6 4 4 2 2]
  change err P 3 [5,4,4,2,2] + err P 3 [6,3,4,2,2] + err P 3 [6,4,3,2,2] +
    err P 3 [6,4,4,1,2] + err P 3 [6,4,4,2,1] = _
  rw [perm P 3 [6,3,4,2,2] [6,4,3,2,2] (by decide),
    perm P 3 [6,4,4,1,2] [6,4,4,2,1] (by decide),
    r3_5_4_4_2_2 P,
    r3_6_4_3_2_2 P,
    r3_6_4_4_2_1 P]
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

private theorem r2_7_3_3_2_1 :
    err P 2 [7,3,3,2,1] =
      12 * err P 0 [5,3,3,2] +
      48 * err P 0 [6,3,2,2] +
      228 * err P 0 [6,3,3] +
      24 * err P 0 [7,2,2,2] +
      672 * err P 0 [7,3,2] := by
  refine (one P 2 [7,3,3,2]).trans ?_
  change (12 : ℝ) * err P 2 [7,3,3,2] = _
  rw [r2_7_3_3_2 P]
  ring

private theorem r3_7_3_3_2_2 :
    err P 3 [7,3,3,2,2] =
      err P 0 [4,3,3,2,2] +
      6 * err P 0 [5,3,2,2,2] +
      66 * err P 0 [5,3,3,2] +
      6 * err P 0 [6,2,2,2,2] +
      326 * err P 0 [6,3,2,2] +
      654 * err P 0 [6,3,3] +
      194 * err P 0 [7,2,2,2] +
      2532 * err P 0 [7,3,2] := by
  rw [step₅ P 2 7 3 3 2 2]
  change err P 2 [6,3,3,2,2] + err P 2 [7,2,3,2,2] + err P 2 [7,3,2,2,2] +
    err P 2 [7,3,3,1,2] + err P 2 [7,3,3,2,1] = _
  rw [perm P 2 [7,2,3,2,2] [7,3,2,2,2] (by decide),
    perm P 2 [7,3,3,1,2] [7,3,3,2,1] (by decide),
    r2_6_3_3_2_2 P,
    r2_7_3_2_2_2 P,
    r2_7_3_3_2_1 P]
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

private theorem r3_7_4_3_2_1 :
    err P 3 [7,4,3,2,1] =
      13 * err P 0 [4,4,3,2] +
      39 * err P 0 [5,3,3,2] +
      39 * err P 0 [5,4,2,2] +
      390 * err P 0 [5,4,3] +
      117 * err P 0 [6,3,2,2] +
      780 * err P 0 [6,3,3] +
      1144 * err P 0 [6,4,2] +
      39 * err P 0 [7,2,2,2] +
      1651 * err P 0 [7,3,2] +
      3224 * err P 0 [7,4] := by
  refine (one P 3 [7,4,3,2]).trans ?_
  change (13 : ℝ) * err P 3 [7,4,3,2] = _
  rw [r3_7_4_3_2 P]
  ring

private theorem r4_7_4_3_2_2 :
    err P 4 [7,4,3,2,2] =
      5 * err P 0 [4,3,3,2,2] +
      4 * err P 0 [4,4,2,2,2] +
      92 * err P 0 [4,4,3,2] +
      18 * err P 0 [5,3,2,2,2] +
      276 * err P 0 [5,3,3,2] +
      340 * err P 0 [5,4,2,2] +
      1434 * err P 0 [5,4,3] +
      12 * err P 0 [6,2,2,2,2] +
      997 * err P 0 [6,3,2,2] +
      2868 * err P 0 [6,3,3] +
      5516 * err P 0 [6,4,2] +
      381 * err P 0 [7,2,2,2] +
      7796 * err P 0 [7,3,2] +
      12208 * err P 0 [7,4] := by
  rw [step₅ P 3 7 4 3 2 2]
  change err P 3 [6,4,3,2,2] + err P 3 [7,3,3,2,2] + err P 3 [7,4,2,2,2] +
    err P 3 [7,4,3,1,2] + err P 3 [7,4,3,2,1] = _
  rw [perm P 3 [7,4,3,1,2] [7,4,3,2,1] (by decide),
    r3_6_4_3_2_2 P,
    r3_7_3_3_2_2 P,
    r3_7_4_2_2_2 P,
    r3_7_4_3_2_1 P]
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

private theorem r3_7_3_3_3_1 :
    err P 3 [7,3,3,3,1] =
      13 * err P 0 [4,3,3,3] +
      117 * err P 0 [5,3,3,2] +
      234 * err P 0 [6,3,2,2] +
      1092 * err P 0 [6,3,3] +
      78 * err P 0 [7,2,2,2] +
      2184 * err P 0 [7,3,2] := by
  refine (one P 3 [7,3,3,3]).trans ?_
  change (13 : ℝ) * err P 3 [7,3,3,3] = _
  rw [r3_7_3_3_3 P]
  ring

private theorem r4_7_3_3_3_2 :
    err P 4 [7,3,3,3,2] =
      err P 0 [3,3,3,3,2] +
      12 * err P 0 [4,3,3,2,2] +
      46 * err P 0 [4,3,3,3] +
      36 * err P 0 [5,3,2,2,2] +
      606 * err P 0 [5,3,3,2] +
      24 * err P 0 [6,2,2,2,2] +
      1596 * err P 0 [6,3,2,2] +
      3972 * err P 0 [6,3,3] +
      660 * err P 0 [7,2,2,2] +
      9780 * err P 0 [7,3,2] := by
  rw [step₅ P 3 7 3 3 3 2]
  change err P 3 [6,3,3,3,2] + err P 3 [7,2,3,3,2] + err P 3 [7,3,2,3,2] +
    err P 3 [7,3,3,2,2] + err P 3 [7,3,3,3,1] = _
  rw [perm P 3 [7,2,3,3,2] [7,3,3,2,2] (by decide),
    perm P 3 [7,3,2,3,2] [7,3,3,2,2] (by decide),
    r3_6_3_3_3_2 P,
    r3_7_3_3_2_2 P,
    r3_7_3_3_3_1 P]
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

private theorem r1_8_2_2_2_1 :
    err P 1 [8,2,2,2,1] =
      11 * err P 0 [7,2,2,2] +
      297 * err P 0 [8,2,2] := by
  refine (one P 1 [8,2,2,2]).trans ?_
  change (11 : ℝ) * err P 1 [8,2,2,2] = _
  rw [r1_8_2_2_2 P]
  ring

private theorem r2_8_2_2_2_2 :
    err P 2 [8,2,2,2,2] =
      err P 0 [6,2,2,2,2] +
      84 * err P 0 [7,2,2,2] +
      1188 * err P 0 [8,2,2] := by
  rw [step₅ P 1 8 2 2 2 2]
  change err P 1 [7,2,2,2,2] + err P 1 [8,1,2,2,2] + err P 1 [8,2,1,2,2] +
    err P 1 [8,2,2,1,2] + err P 1 [8,2,2,2,1] = _
  rw [perm P 1 [8,1,2,2,2] [8,2,2,2,1] (by decide),
    perm P 1 [8,2,1,2,2] [8,2,2,2,1] (by decide),
    perm P 1 [8,2,2,1,2] [8,2,2,2,1] (by decide),
    r1_7_2_2_2_2 P,
    r1_8_2_2_2_1 P]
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

private theorem r2_8_3_2_2_1 :
    err P 2 [8,3,2,2,1] =
      12 * err P 0 [6,3,2,2] +
      24 * err P 0 [7,2,2,2] +
      456 * err P 0 [7,3,2] +
      564 * err P 0 [8,2,2] +
      1920 * err P 0 [8,3] := by
  refine (one P 2 [8,3,2,2]).trans ?_
  change (12 : ℝ) * err P 2 [8,3,2,2] = _
  rw [r2_8_3_2_2 P]
  ring

private theorem r3_8_3_2_2_2 :
    err P 3 [8,3,2,2,2] =
      err P 0 [5,3,2,2,2] +
      3 * err P 0 [6,2,2,2,2] +
      99 * err P 0 [6,3,2,2] +
      229 * err P 0 [7,2,2,2] +
      1962 * err P 0 [7,3,2] +
      2880 * err P 0 [8,2,2] +
      5760 * err P 0 [8,3] := by
  rw [step₅ P 2 8 3 2 2 2]
  change err P 2 [7,3,2,2,2] + err P 2 [8,2,2,2,2] + err P 2 [8,3,1,2,2] +
    err P 2 [8,3,2,1,2] + err P 2 [8,3,2,2,1] = _
  rw [perm P 2 [8,3,1,2,2] [8,3,2,2,1] (by decide),
    perm P 2 [8,3,2,1,2] [8,3,2,2,1] (by decide),
    r2_7_3_2_2_2 P,
    r2_8_2_2_2_2 P,
    r2_8_3_2_2_1 P]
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

private theorem r3_8_3_3_2_1 :
    err P 3 [8,3,3,2,1] =
      13 * err P 0 [5,3,3,2] +
      78 * err P 0 [6,3,2,2] +
      390 * err P 0 [6,3,3] +
      78 * err P 0 [7,2,2,2] +
      2288 * err P 0 [7,3,2] +
      1508 * err P 0 [8,2,2] +
      6448 * err P 0 [8,3] := by
  refine (one P 3 [8,3,3,2]).trans ?_
  change (13 : ℝ) * err P 3 [8,3,3,2] = _
  rw [r3_8_3_3_2 P]
  ring

private theorem r4_8_3_3_2_2 :
    err P 4 [8,3,3,2,2] =
      err P 0 [4,3,3,2,2] +
      8 * err P 0 [5,3,2,2,2] +
      92 * err P 0 [5,3,3,2] +
      12 * err P 0 [6,2,2,2,2] +
      680 * err P 0 [6,3,2,2] +
      1434 * err P 0 [6,3,3] +
      808 * err P 0 [7,2,2,2] +
      11032 * err P 0 [7,3,2] +
      8776 * err P 0 [8,2,2] +
      24416 * err P 0 [8,3] := by
  rw [step₅ P 3 8 3 3 2 2]
  change err P 3 [7,3,3,2,2] + err P 3 [8,2,3,2,2] + err P 3 [8,3,2,2,2] +
    err P 3 [8,3,3,1,2] + err P 3 [8,3,3,2,1] = _
  rw [perm P 3 [8,2,3,2,2] [8,3,2,2,2] (by decide),
    perm P 3 [8,3,3,1,2] [8,3,3,2,1] (by decide),
    r3_7_3_3_2_2 P,
    r3_8_3_2_2_2 P,
    r3_8_3_3_2_1 P]
  ring

private theorem r0_3_3_3_3_2_1 :
    err P 0 [3,3,3,3,2,1] =
      11 * err P 0 [3,3,3,3,2] := by
  refine (one P 0 [3,3,3,3,2]).trans ?_
  change (11 : ℝ) * err P 0 [3,3,3,3,2] = _
  ring

private theorem r1_3_3_3_3_2_2 :
    err P 1 [3,3,3,3,2,2] =
      4 * err P 0 [3,3,3,2,2,2] +
      22 * err P 0 [3,3,3,3,2] := by
  rw [step₆ P 0 3 3 3 3 2 2]
  change err P 0 [2,3,3,3,2,2] + err P 0 [3,2,3,3,2,2] + err P 0 [3,3,2,3,2,2] +
    err P 0 [3,3,3,2,2,2] + err P 0 [3,3,3,3,1,2] + err P 0 [3,3,3,3,2,1] = _
  rw [perm P 0 [2,3,3,3,2,2] [3,3,3,2,2,2] (by decide),
    perm P 0 [3,2,3,3,2,2] [3,3,3,2,2,2] (by decide),
    perm P 0 [3,3,2,3,2,2] [3,3,3,2,2,2] (by decide),
    perm P 0 [3,3,3,3,1,2] [3,3,3,3,2,1] (by decide),
    r0_3_3_3_3_2_1 P]
  ring

private theorem r1_3_3_3_3_3_1 :
    err P 1 [3,3,3,3,3,1] =
      60 * err P 0 [3,3,3,3,2] := by
  refine (one P 1 [3,3,3,3,3]).trans ?_
  change (12 : ℝ) * err P 1 [3,3,3,3,3] = _
  rw [r1_3_3_3_3_3 P]
  ring

private theorem r2_3_3_3_3_3_2 :
    err P 2 [3,3,3,3,3,2] =
      20 * err P 0 [3,3,3,2,2,2] +
      170 * err P 0 [3,3,3,3,2] := by
  rw [step₆ P 1 3 3 3 3 3 2]
  change err P 1 [2,3,3,3,3,2] + err P 1 [3,2,3,3,3,2] + err P 1 [3,3,2,3,3,2] +
    err P 1 [3,3,3,2,3,2] + err P 1 [3,3,3,3,2,2] + err P 1 [3,3,3,3,3,1] = _
  rw [perm P 1 [2,3,3,3,3,2] [3,3,3,3,2,2] (by decide),
    perm P 1 [3,2,3,3,3,2] [3,3,3,3,2,2] (by decide),
    perm P 1 [3,3,2,3,3,2] [3,3,3,3,2,2] (by decide),
    perm P 1 [3,3,3,2,3,2] [3,3,3,3,2,2] (by decide),
    r1_3_3_3_3_2_2 P,
    r1_3_3_3_3_3_1 P]
  ring

private theorem r3_3_3_3_3_3_3 :
    err P 3 [3,3,3,3,3,3] =
      120 * err P 0 [3,3,3,2,2,2] +
      1020 * err P 0 [3,3,3,3,2] := by
  rw [step₆ P 2 3 3 3 3 3 3]
  change err P 2 [2,3,3,3,3,3] + err P 2 [3,2,3,3,3,3] + err P 2 [3,3,2,3,3,3] +
    err P 2 [3,3,3,2,3,3] + err P 2 [3,3,3,3,2,3] + err P 2 [3,3,3,3,3,2] = _
  rw [perm P 2 [2,3,3,3,3,3] [3,3,3,3,3,2] (by decide),
    perm P 2 [3,2,3,3,3,3] [3,3,3,3,3,2] (by decide),
    perm P 2 [3,3,2,3,3,3] [3,3,3,3,3,2] (by decide),
    perm P 2 [3,3,3,2,3,3] [3,3,3,3,3,2] (by decide),
    perm P 2 [3,3,3,3,2,3] [3,3,3,3,3,2] (by decide),
    r2_3_3_3_3_3_2 P]
  ring

private theorem r0_4_3_3_2_2_1 :
    err P 0 [4,3,3,2,2,1] =
      11 * err P 0 [4,3,3,2,2] := by
  refine (one P 0 [4,3,3,2,2]).trans ?_
  change (11 : ℝ) * err P 0 [4,3,3,2,2] = _
  ring

private theorem r1_4_3_3_2_2_2 :
    err P 1 [4,3,3,2,2,2] =
      err P 0 [3,3,3,2,2,2] +
      2 * err P 0 [4,3,2,2,2,2] +
      33 * err P 0 [4,3,3,2,2] := by
  rw [step₆ P 0 4 3 3 2 2 2]
  change err P 0 [3,3,3,2,2,2] + err P 0 [4,2,3,2,2,2] + err P 0 [4,3,2,2,2,2] +
    err P 0 [4,3,3,1,2,2] + err P 0 [4,3,3,2,1,2] + err P 0 [4,3,3,2,2,1] = _
  rw [perm P 0 [4,2,3,2,2,2] [4,3,2,2,2,2] (by decide),
    perm P 0 [4,3,3,1,2,2] [4,3,3,2,2,1] (by decide),
    perm P 0 [4,3,3,2,1,2] [4,3,3,2,2,1] (by decide),
    r0_4_3_3_2_2_1 P]
  ring

private theorem r1_4_3_3_3_2_1 :
    err P 1 [4,3,3,3,2,1] =
      12 * err P 0 [3,3,3,3,2] +
      36 * err P 0 [4,3,3,2,2] +
      120 * err P 0 [4,3,3,3] := by
  refine (one P 1 [4,3,3,3,2]).trans ?_
  change (12 : ℝ) * err P 1 [4,3,3,3,2] = _
  rw [r1_4_3_3_3_2 P]
  ring

private theorem r2_4_3_3_3_2_2 :
    err P 2 [4,3,3,3,2,2] =
      7 * err P 0 [3,3,3,2,2,2] +
      46 * err P 0 [3,3,3,3,2] +
      6 * err P 0 [4,3,2,2,2,2] +
      171 * err P 0 [4,3,3,2,2] +
      240 * err P 0 [4,3,3,3] := by
  rw [step₆ P 1 4 3 3 3 2 2]
  change err P 1 [3,3,3,3,2,2] + err P 1 [4,2,3,3,2,2] + err P 1 [4,3,2,3,2,2] +
    err P 1 [4,3,3,2,2,2] + err P 1 [4,3,3,3,1,2] + err P 1 [4,3,3,3,2,1] = _
  rw [perm P 1 [4,2,3,3,2,2] [4,3,3,2,2,2] (by decide),
    perm P 1 [4,3,2,3,2,2] [4,3,3,2,2,2] (by decide),
    perm P 1 [4,3,3,3,1,2] [4,3,3,3,2,1] (by decide),
    r1_3_3_3_3_2_2 P,
    r1_4_3_3_2_2_2 P,
    r1_4_3_3_3_2_1 P]
  ring

private theorem r2_4_3_3_3_3_1 :
    err P 2 [4,3,3,3,3,1] =
      117 * err P 0 [3,3,3,3,2] +
      156 * err P 0 [4,3,3,2,2] +
      520 * err P 0 [4,3,3,3] := by
  refine (one P 2 [4,3,3,3,3]).trans ?_
  change (13 : ℝ) * err P 2 [4,3,3,3,3] = _
  rw [r2_4_3_3_3_3 P]
  ring

private theorem r3_4_3_3_3_3_2 :
    err P 3 [4,3,3,3,3,2] =
      48 * err P 0 [3,3,3,2,2,2] +
      471 * err P 0 [3,3,3,3,2] +
      24 * err P 0 [4,3,2,2,2,2] +
      840 * err P 0 [4,3,3,2,2] +
      1480 * err P 0 [4,3,3,3] := by
  rw [step₆ P 2 4 3 3 3 3 2]
  change err P 2 [3,3,3,3,3,2] + err P 2 [4,2,3,3,3,2] + err P 2 [4,3,2,3,3,2] +
    err P 2 [4,3,3,2,3,2] + err P 2 [4,3,3,3,2,2] + err P 2 [4,3,3,3,3,1] = _
  rw [perm P 2 [4,2,3,3,3,2] [4,3,3,3,2,2] (by decide),
    perm P 2 [4,3,2,3,3,2] [4,3,3,3,2,2] (by decide),
    perm P 2 [4,3,3,2,3,2] [4,3,3,3,2,2] (by decide),
    r2_3_3_3_3_3_2 P,
    r2_4_3_3_3_2_2 P,
    r2_4_3_3_3_3_1 P]
  ring

private theorem r4_4_3_3_3_3_3 :
    err P 4 [4,3,3,3,3,3] =
      360 * err P 0 [3,3,3,2,2,2] +
      3375 * err P 0 [3,3,3,3,2] +
      120 * err P 0 [4,3,2,2,2,2] +
      4200 * err P 0 [4,3,3,2,2] +
      7400 * err P 0 [4,3,3,3] := by
  rw [step₆ P 3 4 3 3 3 3 3]
  change err P 3 [3,3,3,3,3,3] + err P 3 [4,2,3,3,3,3] + err P 3 [4,3,2,3,3,3] +
    err P 3 [4,3,3,2,3,3] + err P 3 [4,3,3,3,2,3] + err P 3 [4,3,3,3,3,2] = _
  rw [perm P 3 [4,2,3,3,3,3] [4,3,3,3,3,2] (by decide),
    perm P 3 [4,3,2,3,3,3] [4,3,3,3,3,2] (by decide),
    perm P 3 [4,3,3,2,3,3] [4,3,3,3,3,2] (by decide),
    perm P 3 [4,3,3,3,2,3] [4,3,3,3,3,2] (by decide),
    r3_3_3_3_3_3_3 P,
    r3_4_3_3_3_3_2 P]
  ring

theorem last_loop :
    defect P 4 [0,0,0,0,7,5,2,2,2] =
      4 * defect P 4 [4,4,2,2,2] +
      7 * defect P 4 [5,3,2,2,2] +
      552 * defect P 4 [5,4,2,2] +
      4302 * defect P 4 [5,5,2] +
      4 * defect P 4 [6,2,2,2,2] +
      414 * defect P 4 [6,3,2,2] +
      8604 * defect P 4 [6,4,2] +
      26586 * defect P 4 [6,5] +
      148 * defect P 4 [7,2,2,2] +
      4302 * defect P 4 [7,3,2] +
      26586 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,6,5,3,2,2] =
      10 * defect P 4 [4,3,3,2,2] +
      12 * defect P 4 [4,4,2,2,2] +
      276 * defect P 4 [4,4,3,2] +
      21 * defect P 4 [5,3,2,2,2] +
      368 * defect P 4 [5,3,3,2] +
      1020 * defect P 4 [5,4,2,2] +
      4302 * defect P 4 [5,4,3] +
      5516 * defect P 4 [5,5,2] +
      4 * defect P 4 [6,2,2,2,2] +
      442 * defect P 4 [6,3,2,2] +
      1434 * defect P 4 [6,3,3] +
      5516 * defect P 4 [6,4,2] +
      12208 * defect P 4 [6,5] ∧
    defect P 4 [0,0,0,0,6,4,3,3,2] =
      4 * defect P 4 [3,3,3,3,2] +
      39 * defect P 4 [4,3,3,2,2] +
      184 * defect P 4 [4,3,3,3] +
      12 * defect P 4 [4,4,2,2,2] +
      404 * defect P 4 [4,4,3,2] +
      48 * defect P 4 [5,3,2,2,2] +
      987 * defect P 4 [5,3,3,2] +
      532 * defect P 4 [5,4,2,2] +
      2648 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,2,2,2,2] +
      1018 * defect P 4 [6,3,2,2] +
      3071 * defect P 4 [6,3,3] +
      3260 * defect P 4 [6,4,2] ∧
    defect P 4 [0,0,0,0,5,4,4,3,2] =
      12 * defect P 4 [3,3,3,3,2] +
      92 * defect P 4 [4,3,3,2,2] +
      552 * defect P 4 [4,3,3,3] +
      28 * defect P 4 [4,4,2,2,2] +
      1424 * defect P 4 [4,4,3,2] +
      1324 * defect P 4 [4,4,4] +
      30 * defect P 4 [5,3,2,2,2] +
      762 * defect P 4 [5,3,3,2] +
      486 * defect P 4 [5,4,2,2] +
      3494 * defect P 4 [5,4,3] ∧
    defect P 4 [0,0,0,0,5,4,3,3,3] =
      46 * defect P 4 [3,3,3,3,2] +
      156 * defect P 4 [4,3,3,2,2] +
      627 * defect P 4 [4,3,3,3] +
      24 * defect P 4 [4,4,2,2,2] +
      768 * defect P 4 [4,4,3,2] +
      60 * defect P 4 [5,3,2,2,2] +
      1083 * defect P 4 [5,3,3,2] +
      384 * defect P 4 [5,4,2,2] +
      1836 * defect P 4 [5,4,3] ∧
    defect P 4 [0,0,0,0,6,3,3,3,3] =
      17 * defect P 4 [3,3,3,3,2] +
      72 * defect P 4 [4,3,3,2,2] +
      256 * defect P 4 [4,3,3,3] +
      96 * defect P 4 [5,3,2,2,2] +
      1536 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [6,2,2,2,2] +
      1536 * defect P 4 [6,3,2,2] +
      3672 * defect P 4 [6,3,3] ∧
    defect P 4 [0,0,0,0,6,4,4,2,2] =
      20 * defect P 4 [4,3,3,2,2] +
      13 * defect P 4 [4,4,2,2,2] +
      644 * defect P 4 [4,4,3,2] +
      1434 * defect P 4 [4,4,4] +
      24 * defect P 4 [5,3,2,2,2] +
      552 * defect P 4 [5,3,3,2] +
      634 * defect P 4 [5,4,2,2] +
      5736 * defect P 4 [5,4,3] +
      6 * defect P 4 [6,2,2,2,2] +
      634 * defect P 4 [6,3,2,2] +
      2868 * defect P 4 [6,3,3] +
      4560 * defect P 4 [6,4,2] ∧
    defect P 4 [0,0,0,0,7,4,3,2,2] =
      5 * defect P 4 [4,3,3,2,2] +
      4 * defect P 4 [4,4,2,2,2] +
      92 * defect P 4 [4,4,3,2] +
      18 * defect P 4 [5,3,2,2,2] +
      276 * defect P 4 [5,3,3,2] +
      340 * defect P 4 [5,4,2,2] +
      1434 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,2,2,2,2] +
      997 * defect P 4 [6,3,2,2] +
      2868 * defect P 4 [6,3,3] +
      5516 * defect P 4 [6,4,2] +
      381 * defect P 4 [7,2,2,2] +
      7796 * defect P 4 [7,3,2] +
      12208 * defect P 4 [7,4] ∧
    defect P 4 [0,0,0,0,7,3,3,3,2] =
      defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      46 * defect P 4 [4,3,3,3] +
      36 * defect P 4 [5,3,2,2,2] +
      606 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [6,2,2,2,2] +
      1596 * defect P 4 [6,3,2,2] +
      3972 * defect P 4 [6,3,3] +
      660 * defect P 4 [7,2,2,2] +
      9780 * defect P 4 [7,3,2] ∧
    defect P 4 [0,0,0,0,8,3,3,2,2] =
      defect P 4 [4,3,3,2,2] +
      8 * defect P 4 [5,3,2,2,2] +
      92 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [6,2,2,2,2] +
      680 * defect P 4 [6,3,2,2] +
      1434 * defect P 4 [6,3,3] +
      808 * defect P 4 [7,2,2,2] +
      11032 * defect P 4 [7,3,2] +
      8776 * defect P 4 [8,2,2] +
      24416 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,4,3,3,3,3,3] =
      360 * defect P 4 [3,3,3,2,2,2] +
      3375 * defect P 4 [3,3,3,3,2] +
      120 * defect P 4 [4,3,2,2,2,2] +
      4200 * defect P 4 [4,3,3,2,2] +
      7400 * defect P 4 [4,3,3,3] :=
  ⟨r4_7_5_2_2_2 P,
   r4_6_5_3_2_2 P,
   r4_6_4_3_3_2 P,
   r4_5_4_4_3_2 P,
   r4_5_4_3_3_3 P,
   r4_6_3_3_3_3 P,
   r4_6_4_4_2_2 P,
   r4_7_4_3_2_2 P,
   r4_7_3_3_3_2 P,
   r4_8_3_3_2_2 P,
   r4_4_3_3_3_3_3 P⟩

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
  change err P 2 [7,4,2,2] +
    err P 2 [8,3,2,2] +
    err P 2 [8,4,1,2] +
    err P 2 [8,4,2,1] = _
  rw [perm P 2 [8,4,1,2] [8,4,2,1] (by decide),
    r2_7_4_2_2 P,
    r2_8_3_2_2 P,
    r2_8_4_2_1 P]
  ring

private theorem r3_8_4_2_2_1 :
    err P 3 [8,4,2,2,1] =
      13 * err P 0 [5,4,2,2] +
      39 * err P 0 [6,3,2,2] +
      780 * err P 0 [6,4,2] +
      39 * err P 0 [7,2,2,2] +
      1560 * err P 0 [7,3,2] +
      6942 * err P 0 [7,4] +
      897 * err P 0 [8,2,2] +
      6942 * err P 0 [8,3] := by
  refine (one P 3 [8,4,2,2]).trans ?_
  change (13 : ℝ) * err P 3 [8,4,2,2] = _
  rw [r3_8_4_2_2 P]
  ring

private theorem r4_8_4_2_2_2 :
    err P 4 [8,4,2,2,2] =
      err P 0 [4,4,2,2,2] +
      4 * err P 0 [5,3,2,2,2] +
      138 * err P 0 [5,4,2,2] +
      6 * err P 0 [6,2,2,2,2] +
      414 * err P 0 [6,3,2,2] +
      4302 * err P 0 [6,4,2] +
      455 * err P 0 [7,2,2,2] +
      8604 * err P 0 [7,3,2] +
      26586 * err P 0 [7,4] +
      5571 * err P 0 [8,2,2] +
      26586 * err P 0 [8,3] := by
  rw [step₅ P 3 8 4 2 2 2]
  change err P 3 [7,4,2,2,2] +
    err P 3 [8,3,2,2,2] +
    err P 3 [8,4,1,2,2] +
    err P 3 [8,4,2,1,2] +
    err P 3 [8,4,2,2,1] = _
  rw [perm P 3 [8,4,1,2,2] [8,4,2,2,1] (by decide),
    perm P 3 [8,4,2,1,2] [8,4,2,2,1] (by decide),
    r3_7_4_2_2_2 P,
    r3_8_3_2_2_2 P,
    r3_8_4_2_2_1 P]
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

private theorem r2_9_2_2_2_1 :
    err P 2 [9,2,2,2,1] =
      12 * err P 0 [7,2,2,2] +
      684 * err P 0 [8,2,2] +
      5760 * err P 0 [9,2] := by
  refine (one P 2 [9,2,2,2]).trans ?_
  change (12 : ℝ) * err P 2 [9,2,2,2] = _
  rw [r2_9_2_2_2 P]
  ring

private theorem r3_9_2_2_2_2 :
    err P 3 [9,2,2,2,2] =
      err P 0 [6,2,2,2,2] +
      132 * err P 0 [7,2,2,2] +
      3924 * err P 0 [8,2,2] +
      23040 * err P 0 [9,2] := by
  rw [step₅ P 2 9 2 2 2 2]
  change err P 2 [8,2,2,2,2] +
    err P 2 [9,1,2,2,2] +
    err P 2 [9,2,1,2,2] +
    err P 2 [9,2,2,1,2] +
    err P 2 [9,2,2,2,1] = _
  rw [perm P 2 [9,1,2,2,2] [9,2,2,2,1] (by decide),
    perm P 2 [9,2,1,2,2] [9,2,2,2,1] (by decide),
    perm P 2 [9,2,2,1,2] [9,2,2,2,1] (by decide),
    r2_8_2_2_2_2 P,
    r2_9_2_2_2_1 P]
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
  change err P 2 [8,3,2,2] +
    err P 2 [9,2,2,2] +
    err P 2 [9,3,1,2] +
    err P 2 [9,3,2,1] = _
  rw [perm P 2 [9,3,1,2] [9,3,2,1] (by decide),
    r2_8_3_2_2 P,
    r2_9_2_2_2 P,
    r2_9_3_2_1 P]
  ring

private theorem r3_9_3_2_2_1 :
    err P 3 [9,3,2,2,1] =
      13 * err P 0 [6,3,2,2] +
      39 * err P 0 [7,2,2,2] +
      780 * err P 0 [7,3,2] +
      1924 * err P 0 [8,2,2] +
      6942 * err P 0 [8,3] +
      13390 * err P 0 [9,2] := by
  refine (one P 3 [9,3,2,2]).trans ?_
  change (13 : ℝ) * err P 3 [9,3,2,2] = _
  rw [r3_9_3_2_2 P]
  ring

private theorem r4_9_3_2_2_2 :
    err P 4 [9,3,2,2,2] =
      err P 0 [5,3,2,2,2] +
      4 * err P 0 [6,2,2,2,2] +
      138 * err P 0 [6,3,2,2] +
      478 * err P 0 [7,2,2,2] +
      4302 * err P 0 [7,3,2] +
      12576 * err P 0 [8,2,2] +
      26586 * err P 0 [8,3] +
      63210 * err P 0 [9,2] := by
  rw [step₅ P 3 9 3 2 2 2]
  change err P 3 [8,3,2,2,2] +
    err P 3 [9,2,2,2,2] +
    err P 3 [9,3,1,2,2] +
    err P 3 [9,3,2,1,2] +
    err P 3 [9,3,2,2,1] = _
  rw [perm P 3 [9,3,1,2,2] [9,3,2,2,1] (by decide),
    perm P 3 [9,3,2,1,2] [9,3,2,2,1] (by decide),
    r3_8_3_2_2_2 P,
    r3_9_2_2_2_2 P,
    r3_9_3_2_2_1 P]
  ring

theorem mixed_loop :
    defect P 4 [0,0,0,0,8,4,2,2,2] =
      defect P 4 [4,4,2,2,2] +
      4 * defect P 4 [5,3,2,2,2] +
      138 * defect P 4 [5,4,2,2] +
      6 * defect P 4 [6,2,2,2,2] +
      414 * defect P 4 [6,3,2,2] +
      4302 * defect P 4 [6,4,2] +
      455 * defect P 4 [7,2,2,2] +
      8604 * defect P 4 [7,3,2] +
      26586 * defect P 4 [7,4] +
      5571 * defect P 4 [8,2,2] +
      26586 * defect P 4 [8,3] ∧
    defect P 4 [0,0,0,0,9,3,2,2,2] =
      defect P 4 [5,3,2,2,2] +
      4 * defect P 4 [6,2,2,2,2] +
      138 * defect P 4 [6,3,2,2] +
      478 * defect P 4 [7,2,2,2] +
      4302 * defect P 4 [7,3,2] +
      12576 * defect P 4 [8,2,2] +
      26586 * defect P 4 [8,3] +
      63210 * defect P 4 [9,2] :=
  ⟨r4_8_4_2_2_2 P,
   r4_9_3_2_2_2 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
