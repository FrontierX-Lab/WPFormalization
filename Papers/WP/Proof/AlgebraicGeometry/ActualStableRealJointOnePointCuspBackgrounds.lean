import Papers.WP.Proof.Intersection.ShiftedRecursion

/-! Multiplicity vectors for the fifth and sixth background sums. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

theorem backgrounds_5 : backgrounds 5 =
    {![5,0,0,0,0], ![3,1,0,0,0], ![1,2,0,0,0], ![2,0,1,0,0],
      ![0,1,1,0,0], ![1,0,0,1,0], ![0,0,0,0,1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_succ]
  constructor
  · intro h
    norm_num at h
    by_cases h4_1 : l 4 = 1
    · iterate 6 right
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h3_1 : l 3 = 1
    · iterate 5 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h21 : l 2 = 1 ∧ l 1 = 1
    · iterate 4 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h2_1 : l 2 = 1
    · iterate 3 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h1_2 : l 1 = 2
    · iterate 2 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h1_1 : l 1 = 1
    · right; left
      funext i
      fin_cases i <;> norm_num <;> omega
    left
    funext i
    fin_cases i <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num

theorem backgrounds_6 : backgrounds 6 =
    {![6,0,0,0,0,0], ![4,1,0,0,0,0], ![2,2,0,0,0,0], ![0,3,0,0,0,0],
      ![3,0,1,0,0,0], ![1,1,1,0,0,0], ![0,0,2,0,0,0], ![2,0,0,1,0,0],
      ![0,1,0,1,0,0], ![1,0,0,0,1,0], ![0,0,0,0,0,1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_succ]
  constructor
  · intro h
    norm_num at h
    by_cases h5_1 : l 5 = 1
    · iterate 10 right
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h4_1 : l 4 = 1
    · iterate 9 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h31 : l 3 = 1 ∧ l 1 = 1
    · iterate 8 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h3_1 : l 3 = 1
    · iterate 7 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h2_2 : l 2 = 2
    · iterate 6 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h21 : l 2 = 1 ∧ l 1 = 1
    · iterate 5 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h2_1 : l 2 = 1
    · iterate 4 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h1_3 : l 1 = 3
    · iterate 3 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h1_2 : l 1 = 2
    · iterate 2 right
      left
      funext i
      fin_cases i <;> norm_num <;> omega
    by_cases h1_1 : l 1 = 1
    · right; left
      funext i
      fin_cases i <;> norm_num <;> omega
    left
    funext i
    fin_cases i <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
