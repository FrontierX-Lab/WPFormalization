import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The extra four-point test on the genus-four loop and genus-five upper term. -/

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

private theorem r3_11_2_2_1 :
    err P 3 [11,2,2,1] =
      12 * err P 0 [8,2,2] +
      648 * err P 0 [9,2] +
      5112 * err P 0 [10] := by
  refine (one P 3 [11,2,2]).trans ?_
  change (12 : ℝ) * err P 3 [11,2,2] = _
  rw [r3_11_2_2 P]
  ring

private theorem r4_11_2_2_2 :
    err P 4 [11,2,2,2] =
      err P 0 [7,2,2,2] +
      126 * err P 0 [8,2,2] +
      3546 * err P 0 [9,2] +
      19494 * err P 0 [10] := by
  rw [step₄ P 3 11 2 2 2]
  change err P 3 [10,2,2,2] + err P 3 [11,1,2,2] + err P 3 [11,2,1,2] + err P 3 [11,2,2,1] = _
  rw [perm P 3 [11,1,2,2] [11,2,2,1] (by decide),
    perm P 3 [11,2,1,2] [11,2,2,1] (by decide),
    r3_10_2_2_2 P,
    r3_11_2_2_1 P]
  ring

theorem extra_loop :
    defect P 4 [0,0,0,0,11,2,2,2] =
      defect P 4 [7,2,2,2] +
      126 * defect P 4 [8,2,2] +
      3546 * defect P 4 [9,2] +
      19494 * defect P 4 [10] :=
  r4_11_2_2_2 P

theorem extra_upper :
    defect P 5 [0,11,2,2,2] =
      defect P 5 [10,2,2,2] + 33 * defect P 5 [11,2,2] := by
  let d : List ℤ := [11,2,2,2]
  have hs : WP.Stable 5 d.length := by unfold WP.Stable; omega
  have he : defect P 5 (0 :: d) =
      ∑ j ∈ Finset.range d.length, defect P 5 (d.set j (d[j]! - 1)) := by
    simp only [defect,geometricPsi_string 5 d hs,P.string 5 d hs,Finset.sum_sub_distrib]
  norm_num [d, Finset.sum_range_succ] at he
  have ho : defect P 5 [1,11,2,2] = 11 * defect P 5 [11,2,2] := by
    have h : WP.Stable 5 ([11,2,2] : List ℤ).length := by unfold WP.Stable; omega
    rw [defect, defect, geometricPsi_dilaton 5 [11,2,2] h, P.dilaton 5 [11,2,2] h, ← mul_sub]
    norm_num
  rw [he, defect_perm P 5 [11,1,2,2] [1,11,2,2] (by decide),
    defect_perm P 5 [11,2,1,2] [1,11,2,2] (by decide),
    defect_perm P 5 [11,2,2,1] [1,11,2,2] (by decide), ho]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
