import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The multiplicity vectors of total weight nine in the order of the genus-four rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

def entries : List (Fin 9 → ℕ) :=
  [![9,0,0,0,0,0,0,0,0],
   ![7,1,0,0,0,0,0,0,0],
   ![6,0,1,0,0,0,0,0,0],
   ![5,2,0,0,0,0,0,0,0],
   ![5,0,0,1,0,0,0,0,0],
   ![4,1,1,0,0,0,0,0,0],
   ![4,0,0,0,1,0,0,0,0],
   ![3,3,0,0,0,0,0,0,0],
   ![3,1,0,1,0,0,0,0,0],
   ![3,0,2,0,0,0,0,0,0],
   ![3,0,0,0,0,1,0,0,0],
   ![2,2,1,0,0,0,0,0,0],
   ![2,1,0,0,1,0,0,0,0],
   ![2,0,1,1,0,0,0,0,0],
   ![2,0,0,0,0,0,1,0,0],
   ![1,4,0,0,0,0,0,0,0],
   ![1,2,0,1,0,0,0,0,0],
   ![1,1,2,0,0,0,0,0,0],
   ![1,1,0,0,0,1,0,0,0],
   ![1,0,1,0,1,0,0,0,0],
   ![1,0,0,2,0,0,0,0,0],
   ![1,0,0,0,0,0,0,1,0],
   ![0,3,1,0,0,0,0,0,0],
   ![0,2,0,0,1,0,0,0,0],
   ![0,1,1,1,0,0,0,0,0],
   ![0,1,0,0,0,0,1,0,0],
   ![0,0,3,0,0,0,0,0,0],
   ![0,0,1,0,0,1,0,0,0],
   ![0,0,0,1,1,0,0,0,0],
   ![0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 4000000 in
-- Splitting by multiplicities and checking nine coordinates in each of thirty rows.
set_option maxRecDepth 4096 in
theorem backgrounds_nine : backgrounds 9 = entries.toFinset := by
  ext l
  rw [mem_backgrounds_iff, List.mem_toFinset]
  simp only [entries, List.mem_cons, Fin.sum_univ_succ]
  constructor
  · intro h
    norm_num at h
    have : l 8 ≤ 1 := by omega
    interval_cases h8 : l 8
    · have : l 7 ≤ 1 := by omega
      interval_cases h7 : l 7
      · have : l 6 ≤ 1 := by omega
        interval_cases h6 : l 6
        · have : l 5 ≤ 1 := by omega
          interval_cases h5 : l 5
          · have : l 4 ≤ 1 := by omega
            interval_cases h4 : l 4
            · have : l 3 ≤ 2 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 3 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 4 := by omega
                  interval_cases h1 : l 1
                  · left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 1 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 3 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 7 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 15 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 1 ≤ 3 := by omega
                  interval_cases h1 : l 1
                  · iterate 2 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 5 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 11 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 22 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 9 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 17 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · iterate 26 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 2 := by omega
                  interval_cases h1 : l 1
                  · iterate 4 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 8 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 16 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 13 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 24 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
              · iterate 20 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
            · have : l 3 ≤ 1 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 2 := by omega
                  interval_cases h1 : l 1
                  · iterate 6 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 12 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 23 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · iterate 19 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · iterate 28 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
          · have h4 : l 4 = 0 := by omega
            have h3 : l 3 = 0 := by omega
            have : l 2 ≤ 1 := by omega
            interval_cases h2 : l 2
            · have : l 1 ≤ 1 := by omega
              interval_cases h1 : l 1
              · iterate 10 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
              · iterate 18 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
            · iterate 27 right
              left
              funext k
              fin_cases k <;> norm_num <;> omega
        · have h5 : l 5 = 0 := by omega
          have h4 : l 4 = 0 := by omega
          have h3 : l 3 = 0 := by omega
          have h2 : l 2 = 0 := by omega
          have : l 1 ≤ 1 := by omega
          interval_cases h1 : l 1
          · iterate 14 right
            left
            funext k
            fin_cases k <;> norm_num <;> omega
          · iterate 25 right
            left
            funext k
            fin_cases k <;> norm_num <;> omega
      · iterate 21 right
        left
        funext k
        fin_cases k <;> norm_num <;> omega
    · iterate 29 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
      norm_num at *

set_option maxHeartbeats 3000000 in
-- Kernel reduction compares the thirty function vectors pairwise.
set_option maxRecDepth 4096 in
theorem entries_nodup : entries.Nodup := by
  decide

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
