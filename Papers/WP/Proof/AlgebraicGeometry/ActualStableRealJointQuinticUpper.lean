import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! String reductions for the sixteen genus-five tests. -/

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

private theorem step₂ (k : ℕ) (x y : ℤ) :
    err P (k+1) [x,y] = err P k [x-1,y] + err P k [x,y-1] := by
  rw [err_step]
  norm_num [Finset.sum_range_succ]

private theorem step₃ (k : ℕ) (x y z : ℤ) :
    err P (k+1) [x,y,z] = err P k [x-1,y,z] + err P k [x,y-1,z] + err P k [x,y,z-1] := by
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

private theorem r1_6_5_5 :
    err P 1 [6,5,5] =
      err P 0 [5,5,5] +
      2 * err P 0 [6,5,4] := by
  rw [step₃ P 0 6 5 5]
  change err P 0 [5,5,5] + err P 0 [6,4,5] + err P 0 [6,5,4] = _
  rw [perm P 0 [6,4,5] [6,5,4] (by decide)]
  ring

private theorem r1_7_5_4 :
    err P 1 [7,5,4] =
      err P 0 [6,5,4] +
      err P 0 [7,4,4] +
      err P 0 [7,5,3] := by
  rw [step₃ P 0 7 5 4]
  change err P 0 [6,5,4] + err P 0 [7,4,4] + err P 0 [7,5,3] = _
  ring

private theorem r1_7_6_3 :
    err P 1 [7,6,3] =
      err P 0 [6,6,3] +
      err P 0 [7,5,3] +
      err P 0 [7,6,2] := by
  rw [step₃ P 0 7 6 3]
  change err P 0 [6,6,3] + err P 0 [7,5,3] + err P 0 [7,6,2] = _
  ring

private theorem r1_8_4_4 :
    err P 1 [8,4,4] =
      err P 0 [7,4,4] +
      2 * err P 0 [8,4,3] := by
  rw [step₃ P 0 8 4 4]
  change err P 0 [7,4,4] + err P 0 [8,3,4] + err P 0 [8,4,3] = _
  rw [perm P 0 [8,3,4] [8,4,3] (by decide)]
  ring

private theorem r1_8_5_3 :
    err P 1 [8,5,3] =
      err P 0 [7,5,3] +
      err P 0 [8,4,3] +
      err P 0 [8,5,2] := by
  rw [step₃ P 0 8 5 3]
  change err P 0 [7,5,3] + err P 0 [8,4,3] + err P 0 [8,5,2] = _
  ring

private theorem r0_8_6_1 :
    err P 0 [8,6,1] =
      10 * err P 0 [8,6] := by
  refine (one P 0 [8,6]).trans ?_
  change (10 : ℝ) * err P 0 [8,6] = _
  ring

private theorem r1_8_6_2 :
    err P 1 [8,6,2] =
      err P 0 [7,6,2] +
      err P 0 [8,5,2] +
      10 * err P 0 [8,6] := by
  rw [step₃ P 0 8 6 2]
  change err P 0 [7,6,2] + err P 0 [8,5,2] + err P 0 [8,6,1] = _
  rw [r0_8_6_1 P]

private theorem r1_9_4_3 :
    err P 1 [9,4,3] =
      err P 0 [8,4,3] +
      err P 0 [9,3,3] +
      err P 0 [9,4,2] := by
  rw [step₃ P 0 9 4 3]
  change err P 0 [8,4,3] + err P 0 [9,3,3] + err P 0 [9,4,2] = _
  ring

private theorem r0_9_5_1 :
    err P 0 [9,5,1] =
      10 * err P 0 [9,5] := by
  refine (one P 0 [9,5]).trans ?_
  change (10 : ℝ) * err P 0 [9,5] = _
  ring

private theorem r1_9_5_2 :
    err P 1 [9,5,2] =
      err P 0 [8,5,2] +
      err P 0 [9,4,2] +
      10 * err P 0 [9,5] := by
  rw [step₃ P 0 9 5 2]
  change err P 0 [8,5,2] + err P 0 [9,4,2] + err P 0 [9,5,1] = _
  rw [r0_9_5_1 P]

private theorem r1_9_6 :
    err P 1 [9,6] =
      err P 0 [8,6] +
      err P 0 [9,5] := by
  rw [step₂ P 0 9 6]
  change err P 0 [8,6] + err P 0 [9,5] = _
  ring

private theorem r1_10_3_3 :
    err P 1 [10,3,3] =
      err P 0 [9,3,3] +
      2 * err P 0 [10,3,2] := by
  rw [step₃ P 0 10 3 3]
  change err P 0 [9,3,3] + err P 0 [10,2,3] + err P 0 [10,3,2] = _
  rw [perm P 0 [10,2,3] [10,3,2] (by decide)]
  ring

private theorem r0_10_4_1 :
    err P 0 [10,4,1] =
      10 * err P 0 [10,4] := by
  refine (one P 0 [10,4]).trans ?_
  change (10 : ℝ) * err P 0 [10,4] = _
  ring

private theorem r1_10_4_2 :
    err P 1 [10,4,2] =
      err P 0 [9,4,2] +
      err P 0 [10,3,2] +
      10 * err P 0 [10,4] := by
  rw [step₃ P 0 10 4 2]
  change err P 0 [9,4,2] + err P 0 [10,3,2] + err P 0 [10,4,1] = _
  rw [r0_10_4_1 P]

private theorem r1_10_5 :
    err P 1 [10,5] =
      err P 0 [9,5] +
      err P 0 [10,4] := by
  rw [step₂ P 0 10 5]
  change err P 0 [9,5] + err P 0 [10,4] = _
  ring

private theorem r0_11_3_1 :
    err P 0 [11,3,1] =
      10 * err P 0 [11,3] := by
  refine (one P 0 [11,3]).trans ?_
  change (10 : ℝ) * err P 0 [11,3] = _
  ring

private theorem r1_11_3_2 :
    err P 1 [11,3,2] =
      err P 0 [10,3,2] +
      err P 0 [11,2,2] +
      10 * err P 0 [11,3] := by
  rw [step₃ P 0 11 3 2]
  change err P 0 [10,3,2] + err P 0 [11,2,2] + err P 0 [11,3,1] = _
  rw [r0_11_3_1 P]

private theorem r1_11_4 :
    err P 1 [11,4] =
      err P 0 [10,4] +
      err P 0 [11,3] := by
  rw [step₂ P 0 11 4]
  change err P 0 [10,4] + err P 0 [11,3] = _
  ring

private theorem r0_12_2_1 :
    err P 0 [12,2,1] =
      10 * err P 0 [12,2] := by
  refine (one P 0 [12,2]).trans ?_
  change (10 : ℝ) * err P 0 [12,2] = _
  ring

private theorem r1_12_2_2 :
    err P 1 [12,2,2] =
      err P 0 [11,2,2] +
      20 * err P 0 [12,2] := by
  rw [step₃ P 0 12 2 2]
  change err P 0 [11,2,2] + err P 0 [12,1,2] + err P 0 [12,2,1] = _
  rw [perm P 0 [12,1,2] [12,2,1] (by decide),
    r0_12_2_1 P]
  ring

private theorem r1_12_3 :
    err P 1 [12,3] =
      err P 0 [11,3] +
      err P 0 [12,2] := by
  rw [step₂ P 0 12 3]
  change err P 0 [11,3] + err P 0 [12,2] = _
  ring

theorem upper_rows :
    defect P 5 [0,6,5,5] =
      defect P 5 [5,5,5] +
      2 * defect P 5 [6,5,4] ∧
    defect P 5 [0,7,5,4] =
      defect P 5 [6,5,4] +
      defect P 5 [7,4,4] +
      defect P 5 [7,5,3] ∧
    defect P 5 [0,7,6,3] =
      defect P 5 [6,6,3] +
      defect P 5 [7,5,3] +
      defect P 5 [7,6,2] ∧
    defect P 5 [0,8,4,4] =
      defect P 5 [7,4,4] +
      2 * defect P 5 [8,4,3] ∧
    defect P 5 [0,8,5,3] =
      defect P 5 [7,5,3] +
      defect P 5 [8,4,3] +
      defect P 5 [8,5,2] ∧
    defect P 5 [0,8,6,2] =
      defect P 5 [7,6,2] +
      defect P 5 [8,5,2] +
      10 * defect P 5 [8,6] ∧
    defect P 5 [0,9,4,3] =
      defect P 5 [8,4,3] +
      defect P 5 [9,3,3] +
      defect P 5 [9,4,2] ∧
    defect P 5 [0,9,5,2] =
      defect P 5 [8,5,2] +
      defect P 5 [9,4,2] +
      10 * defect P 5 [9,5] ∧
    defect P 5 [0,9,6] =
      defect P 5 [8,6] +
      defect P 5 [9,5] ∧
    defect P 5 [0,10,3,3] =
      defect P 5 [9,3,3] +
      2 * defect P 5 [10,3,2] ∧
    defect P 5 [0,10,4,2] =
      defect P 5 [9,4,2] +
      defect P 5 [10,3,2] +
      10 * defect P 5 [10,4] ∧
    defect P 5 [0,10,5] =
      defect P 5 [9,5] +
      defect P 5 [10,4] ∧
    defect P 5 [0,11,3,2] =
      defect P 5 [10,3,2] +
      defect P 5 [11,2,2] +
      10 * defect P 5 [11,3] ∧
    defect P 5 [0,11,4] =
      defect P 5 [10,4] +
      defect P 5 [11,3] ∧
    defect P 5 [0,12,2,2] =
      defect P 5 [11,2,2] +
      20 * defect P 5 [12,2] ∧
    defect P 5 [0,12,3] =
      defect P 5 [11,3] +
      defect P 5 [12,2] :=
  ⟨r1_6_5_5 P,
   r1_7_5_4 P,
   r1_7_6_3 P,
   r1_8_4_4 P,
   r1_8_5_3 P,
   r1_8_6_2 P,
   r1_9_4_3 P,
   r1_9_5_2 P,
   r1_9_6 P,
   r1_10_3_3 P,
   r1_10_4_2 P,
   r1_10_5 P,
   r1_11_3_2 P,
   r1_11_4 P,
   r1_12_2_2 P,
   r1_12_3 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
