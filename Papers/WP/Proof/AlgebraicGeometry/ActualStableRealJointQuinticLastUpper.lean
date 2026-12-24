import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Upper string reductions for the five- and six-point tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

private def err (k : ℕ) (d : List ℤ) : ℝ :=
  defect P 5 (List.replicate k 0 ++ d)

private theorem err_step (k : ℕ) (d : List ℤ) :
    err P (k+1) d = ∑ j ∈ Finset.range d.length, err P k (d.set j (d[j]! - 1)) := by
  let L := List.replicate k (0:ℤ) ++ d
  have hn : L.length = k + d.length := by simp [L]
  have hs : WP.Stable 5 L.length := by unfold WP.Stable; omega
  have he : defect P 5 (0 :: L) =
      ∑ j ∈ Finset.range L.length, defect P 5 (L.set j (L[j]! - 1)) := by
    simp only [defect,geometricPsi_string 5 L hs,P.string 5 L hs,Finset.sum_sub_distrib]
  rw [err,List.replicate_succ,List.cons_append,he,hn,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, defect P 5 (L.set j (L[j]! - 1))) = 0 := by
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
    err P k (d ++ [1]) = ((8 + k + d.length : ℕ) : ℝ) * err P k d := by
  let L := List.replicate k (0 : ℤ) ++ d
  have hs : WP.Stable 5 L.length := by unfold WP.Stable; omega
  unfold err
  rw [← List.append_assoc,defect_perm P 5 _ _ (List.perm_append_comm (l₁ := L) (l₂ := [1]))]
  change defect P 5 (1 :: L) = _
  rw [defect, defect, geometricPsi_dilaton 5 L hs, P.dilaton 5 L hs, ← mul_sub]
  congr 1
  simp [L]
  ring

private theorem perm (k : ℕ) (d e : List ℤ) (h : d.Perm e) : err P k d = err P k e :=
  defect_perm P 5 _ _ (h.append_left _)

private theorem r0_7_5_2_2_1 :
    err P 0 [7,5,2,2,1] =
      12 * err P 0 [7,5,2,2] := by
  refine (one P 0 [7,5,2,2]).trans ?_
  change (12 : ℝ) * err P 0 [7,5,2,2] = _
  ring

private theorem r1_7_5_2_2_2 :
    err P 1 [7,5,2,2,2] =
      err P 0 [6,5,2,2,2] +
      err P 0 [7,4,2,2,2] +
      36 * err P 0 [7,5,2,2] := by
  rw [step₅ P 0 7 5 2 2 2]
  change err P 0 [6,5,2,2,2] + err P 0 [7,4,2,2,2] + err P 0 [7,5,1,2,2] +
    err P 0 [7,5,2,1,2] + err P 0 [7,5,2,2,1] = _
  rw [perm P 0 [7,5,1,2,2] [7,5,2,2,1] (by decide),
    perm P 0 [7,5,2,1,2] [7,5,2,2,1] (by decide),
    r0_7_5_2_2_1 P]
  ring

private theorem r0_6_5_3_2_1 :
    err P 0 [6,5,3,2,1] =
      12 * err P 0 [6,5,3,2] := by
  refine (one P 0 [6,5,3,2]).trans ?_
  change (12 : ℝ) * err P 0 [6,5,3,2] = _
  ring

private theorem r1_6_5_3_2_2 :
    err P 1 [6,5,3,2,2] =
      err P 0 [5,5,3,2,2] +
      err P 0 [6,4,3,2,2] +
      err P 0 [6,5,2,2,2] +
      24 * err P 0 [6,5,3,2] := by
  rw [step₅ P 0 6 5 3 2 2]
  change err P 0 [5,5,3,2,2] + err P 0 [6,4,3,2,2] + err P 0 [6,5,2,2,2] +
    err P 0 [6,5,3,1,2] + err P 0 [6,5,3,2,1] = _
  rw [perm P 0 [6,5,3,1,2] [6,5,3,2,1] (by decide),
    r0_6_5_3_2_1 P]
  ring

private theorem r0_6_4_3_3_1 :
    err P 0 [6,4,3,3,1] =
      12 * err P 0 [6,4,3,3] := by
  refine (one P 0 [6,4,3,3]).trans ?_
  change (12 : ℝ) * err P 0 [6,4,3,3] = _
  ring

private theorem r1_6_4_3_3_2 :
    err P 1 [6,4,3,3,2] =
      err P 0 [5,4,3,3,2] +
      err P 0 [6,3,3,3,2] +
      2 * err P 0 [6,4,3,2,2] +
      12 * err P 0 [6,4,3,3] := by
  rw [step₅ P 0 6 4 3 3 2]
  change err P 0 [5,4,3,3,2] + err P 0 [6,3,3,3,2] + err P 0 [6,4,2,3,2] +
    err P 0 [6,4,3,2,2] + err P 0 [6,4,3,3,1] = _
  rw [perm P 0 [6,4,2,3,2] [6,4,3,2,2] (by decide),
    r0_6_4_3_3_1 P]
  ring

private theorem r0_5_4_4_3_1 :
    err P 0 [5,4,4,3,1] =
      12 * err P 0 [5,4,4,3] := by
  refine (one P 0 [5,4,4,3]).trans ?_
  change (12 : ℝ) * err P 0 [5,4,4,3] = _
  ring

private theorem r1_5_4_4_3_2 :
    err P 1 [5,4,4,3,2] =
      err P 0 [4,4,4,3,2] +
      2 * err P 0 [5,4,3,3,2] +
      err P 0 [5,4,4,2,2] +
      12 * err P 0 [5,4,4,3] := by
  rw [step₅ P 0 5 4 4 3 2]
  change err P 0 [4,4,4,3,2] + err P 0 [5,3,4,3,2] + err P 0 [5,4,3,3,2] +
    err P 0 [5,4,4,2,2] + err P 0 [5,4,4,3,1] = _
  rw [perm P 0 [5,3,4,3,2] [5,4,3,3,2] (by decide),
    r0_5_4_4_3_1 P]
  ring

private theorem r1_5_4_3_3_3 :
    err P 1 [5,4,3,3,3] =
      err P 0 [4,4,3,3,3] +
      err P 0 [5,3,3,3,3] +
      3 * err P 0 [5,4,3,3,2] := by
  rw [step₅ P 0 5 4 3 3 3]
  change err P 0 [4,4,3,3,3] + err P 0 [5,3,3,3,3] + err P 0 [5,4,2,3,3] +
    err P 0 [5,4,3,2,3] + err P 0 [5,4,3,3,2] = _
  rw [perm P 0 [5,4,2,3,3] [5,4,3,3,2] (by decide),
    perm P 0 [5,4,3,2,3] [5,4,3,3,2] (by decide)]
  ring

private theorem r1_6_3_3_3_3 :
    err P 1 [6,3,3,3,3] =
      err P 0 [5,3,3,3,3] +
      4 * err P 0 [6,3,3,3,2] := by
  rw [step₅ P 0 6 3 3 3 3]
  change err P 0 [5,3,3,3,3] + err P 0 [6,2,3,3,3] + err P 0 [6,3,2,3,3] +
    err P 0 [6,3,3,2,3] + err P 0 [6,3,3,3,2] = _
  rw [perm P 0 [6,2,3,3,3] [6,3,3,3,2] (by decide),
    perm P 0 [6,3,2,3,3] [6,3,3,3,2] (by decide),
    perm P 0 [6,3,3,2,3] [6,3,3,3,2] (by decide)]
  ring

private theorem r0_6_4_4_2_1 :
    err P 0 [6,4,4,2,1] =
      12 * err P 0 [6,4,4,2] := by
  refine (one P 0 [6,4,4,2]).trans ?_
  change (12 : ℝ) * err P 0 [6,4,4,2] = _
  ring

private theorem r1_6_4_4_2_2 :
    err P 1 [6,4,4,2,2] =
      err P 0 [5,4,4,2,2] +
      2 * err P 0 [6,4,3,2,2] +
      24 * err P 0 [6,4,4,2] := by
  rw [step₅ P 0 6 4 4 2 2]
  change err P 0 [5,4,4,2,2] + err P 0 [6,3,4,2,2] + err P 0 [6,4,3,2,2] +
    err P 0 [6,4,4,1,2] + err P 0 [6,4,4,2,1] = _
  rw [perm P 0 [6,3,4,2,2] [6,4,3,2,2] (by decide),
    perm P 0 [6,4,4,1,2] [6,4,4,2,1] (by decide),
    r0_6_4_4_2_1 P]
  ring

private theorem r0_7_4_3_2_1 :
    err P 0 [7,4,3,2,1] =
      12 * err P 0 [7,4,3,2] := by
  refine (one P 0 [7,4,3,2]).trans ?_
  change (12 : ℝ) * err P 0 [7,4,3,2] = _
  ring

private theorem r1_7_4_3_2_2 :
    err P 1 [7,4,3,2,2] =
      err P 0 [6,4,3,2,2] +
      err P 0 [7,3,3,2,2] +
      err P 0 [7,4,2,2,2] +
      24 * err P 0 [7,4,3,2] := by
  rw [step₅ P 0 7 4 3 2 2]
  change err P 0 [6,4,3,2,2] + err P 0 [7,3,3,2,2] + err P 0 [7,4,2,2,2] +
    err P 0 [7,4,3,1,2] + err P 0 [7,4,3,2,1] = _
  rw [perm P 0 [7,4,3,1,2] [7,4,3,2,1] (by decide),
    r0_7_4_3_2_1 P]
  ring

private theorem r0_7_3_3_3_1 :
    err P 0 [7,3,3,3,1] =
      12 * err P 0 [7,3,3,3] := by
  refine (one P 0 [7,3,3,3]).trans ?_
  change (12 : ℝ) * err P 0 [7,3,3,3] = _
  ring

private theorem r1_7_3_3_3_2 :
    err P 1 [7,3,3,3,2] =
      err P 0 [6,3,3,3,2] +
      3 * err P 0 [7,3,3,2,2] +
      12 * err P 0 [7,3,3,3] := by
  rw [step₅ P 0 7 3 3 3 2]
  change err P 0 [6,3,3,3,2] + err P 0 [7,2,3,3,2] + err P 0 [7,3,2,3,2] +
    err P 0 [7,3,3,2,2] + err P 0 [7,3,3,3,1] = _
  rw [perm P 0 [7,2,3,3,2] [7,3,3,2,2] (by decide),
    perm P 0 [7,3,2,3,2] [7,3,3,2,2] (by decide),
    r0_7_3_3_3_1 P]
  ring

private theorem r0_8_3_3_2_1 :
    err P 0 [8,3,3,2,1] =
      12 * err P 0 [8,3,3,2] := by
  refine (one P 0 [8,3,3,2]).trans ?_
  change (12 : ℝ) * err P 0 [8,3,3,2] = _
  ring

private theorem r1_8_3_3_2_2 :
    err P 1 [8,3,3,2,2] =
      err P 0 [7,3,3,2,2] +
      2 * err P 0 [8,3,2,2,2] +
      24 * err P 0 [8,3,3,2] := by
  rw [step₅ P 0 8 3 3 2 2]
  change err P 0 [7,3,3,2,2] + err P 0 [8,2,3,2,2] + err P 0 [8,3,2,2,2] +
    err P 0 [8,3,3,1,2] + err P 0 [8,3,3,2,1] = _
  rw [perm P 0 [8,2,3,2,2] [8,3,2,2,2] (by decide),
    perm P 0 [8,3,3,1,2] [8,3,3,2,1] (by decide),
    r0_8_3_3_2_1 P]
  ring

private theorem r1_4_3_3_3_3_3 :
    err P 1 [4,3,3,3,3,3] =
      err P 0 [3,3,3,3,3,3] +
      5 * err P 0 [4,3,3,3,3,2] := by
  rw [step₆ P 0 4 3 3 3 3 3]
  change err P 0 [3,3,3,3,3,3] + err P 0 [4,2,3,3,3,3] + err P 0 [4,3,2,3,3,3] +
    err P 0 [4,3,3,2,3,3] + err P 0 [4,3,3,3,2,3] + err P 0 [4,3,3,3,3,2] = _
  rw [perm P 0 [4,2,3,3,3,3] [4,3,3,3,3,2] (by decide),
    perm P 0 [4,3,2,3,3,3] [4,3,3,3,3,2] (by decide),
    perm P 0 [4,3,3,2,3,3] [4,3,3,3,3,2] (by decide),
    perm P 0 [4,3,3,3,2,3] [4,3,3,3,3,2] (by decide)]
  ring

theorem last_upper :
    defect P 5 [0,7,5,2,2,2] =
      defect P 5 [6,5,2,2,2] +
      defect P 5 [7,4,2,2,2] +
      36 * defect P 5 [7,5,2,2] ∧
    defect P 5 [0,6,5,3,2,2] =
      defect P 5 [5,5,3,2,2] +
      defect P 5 [6,4,3,2,2] +
      defect P 5 [6,5,2,2,2] +
      24 * defect P 5 [6,5,3,2] ∧
    defect P 5 [0,6,4,3,3,2] =
      defect P 5 [5,4,3,3,2] +
      defect P 5 [6,3,3,3,2] +
      2 * defect P 5 [6,4,3,2,2] +
      12 * defect P 5 [6,4,3,3] ∧
    defect P 5 [0,5,4,4,3,2] =
      defect P 5 [4,4,4,3,2] +
      2 * defect P 5 [5,4,3,3,2] +
      defect P 5 [5,4,4,2,2] +
      12 * defect P 5 [5,4,4,3] ∧
    defect P 5 [0,5,4,3,3,3] =
      defect P 5 [4,4,3,3,3] +
      defect P 5 [5,3,3,3,3] +
      3 * defect P 5 [5,4,3,3,2] ∧
    defect P 5 [0,6,3,3,3,3] =
      defect P 5 [5,3,3,3,3] +
      4 * defect P 5 [6,3,3,3,2] ∧
    defect P 5 [0,6,4,4,2,2] =
      defect P 5 [5,4,4,2,2] +
      2 * defect P 5 [6,4,3,2,2] +
      24 * defect P 5 [6,4,4,2] ∧
    defect P 5 [0,7,4,3,2,2] =
      defect P 5 [6,4,3,2,2] +
      defect P 5 [7,3,3,2,2] +
      defect P 5 [7,4,2,2,2] +
      24 * defect P 5 [7,4,3,2] ∧
    defect P 5 [0,7,3,3,3,2] =
      defect P 5 [6,3,3,3,2] +
      3 * defect P 5 [7,3,3,2,2] +
      12 * defect P 5 [7,3,3,3] ∧
    defect P 5 [0,8,3,3,2,2] =
      defect P 5 [7,3,3,2,2] +
      2 * defect P 5 [8,3,2,2,2] +
      24 * defect P 5 [8,3,3,2] ∧
    defect P 5 [0,4,3,3,3,3,3] =
      defect P 5 [3,3,3,3,3,3] +
      5 * defect P 5 [4,3,3,3,3,2] :=
  ⟨r1_7_5_2_2_2 P,
   r1_6_5_3_2_2 P,
   r1_6_4_3_3_2 P,
   r1_5_4_4_3_2 P,
   r1_5_4_3_3_3 P,
   r1_6_3_3_3_3 P,
   r1_6_4_4_2_2 P,
   r1_7_4_3_2_2 P,
   r1_7_3_3_3_2 P,
   r1_8_3_3_2_2 P,
   r1_4_3_3_3_3_3 P⟩

private theorem r0_8_4_2_2_1 :
    err P 0 [8,4,2,2,1] =
      12 * err P 0 [8,4,2,2] := by
  refine (one P 0 [8,4,2,2]).trans ?_
  change (12 : ℝ) * err P 0 [8,4,2,2] = _
  ring

private theorem r1_8_4_2_2_2 :
    err P 1 [8,4,2,2,2] =
      err P 0 [7,4,2,2,2] +
      err P 0 [8,3,2,2,2] +
      36 * err P 0 [8,4,2,2] := by
  rw [step₅ P 0 8 4 2 2 2]
  change err P 0 [7,4,2,2,2] +
    err P 0 [8,3,2,2,2] +
    err P 0 [8,4,1,2,2] +
    err P 0 [8,4,2,1,2] +
    err P 0 [8,4,2,2,1] = _
  rw [perm P 0 [8,4,1,2,2] [8,4,2,2,1] (by decide),
    perm P 0 [8,4,2,1,2] [8,4,2,2,1] (by decide),
    r0_8_4_2_2_1 P]
  ring

private theorem r0_9_3_2_2_1 :
    err P 0 [9,3,2,2,1] =
      12 * err P 0 [9,3,2,2] := by
  refine (one P 0 [9,3,2,2]).trans ?_
  change (12 : ℝ) * err P 0 [9,3,2,2] = _
  ring

private theorem r1_9_3_2_2_2 :
    err P 1 [9,3,2,2,2] =
      err P 0 [8,3,2,2,2] +
      err P 0 [9,2,2,2,2] +
      36 * err P 0 [9,3,2,2] := by
  rw [step₅ P 0 9 3 2 2 2]
  change err P 0 [8,3,2,2,2] +
    err P 0 [9,2,2,2,2] +
    err P 0 [9,3,1,2,2] +
    err P 0 [9,3,2,1,2] +
    err P 0 [9,3,2,2,1] = _
  rw [perm P 0 [9,3,1,2,2] [9,3,2,2,1] (by decide),
    perm P 0 [9,3,2,1,2] [9,3,2,2,1] (by decide),
    r0_9_3_2_2_1 P]
  ring

theorem mixed_upper :
    defect P 5 [0,8,4,2,2,2] =
      defect P 5 [7,4,2,2,2] +
      defect P 5 [8,3,2,2,2] +
      36 * defect P 5 [8,4,2,2] ∧
    defect P 5 [0,9,3,2,2,2] =
      defect P 5 [8,3,2,2,2] +
      defect P 5 [9,2,2,2,2] +
      36 * defect P 5 [9,3,2,2] :=
  ⟨r1_8_4_2_2_2 P,
   r1_9_3_2_2_2 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
