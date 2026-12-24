import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Weight-nine and weight-twelve backgrounds with at most three parts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

def entries4 : List (Fin 9 → ℕ) :=
  [![0,0,3,0,0,0,0,0,0],
   ![0,1,1,1,0,0,0,0,0],
   ![1,0,0,2,0,0,0,0,0],
   ![0,2,0,0,1,0,0,0,0],
   ![1,0,1,0,1,0,0,0,0],
   ![0,0,0,1,1,0,0,0,0],
   ![1,1,0,0,0,1,0,0,0],
   ![0,0,1,0,0,1,0,0,0],
   ![2,0,0,0,0,0,1,0,0],
   ![0,1,0,0,0,0,1,0,0],
   ![1,0,0,0,0,0,0,1,0],
   ![0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 4800000 in
-- Enumerate the multiplicities of total weight 9 on at most three points.
set_option maxRecDepth 4096 in
theorem entries4_eq :
    (backgrounds 9).filter (fun l => (∑ i, l i) ≤ 3) = entries4.toFinset := by
  ext l
  rw [Finset.mem_filter, mem_backgrounds_iff, List.mem_toFinset]
  simp only [entries4, List.mem_cons, Fin.sum_univ_succ]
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
              · left
                funext k
                fin_cases k <;> norm_num <;> omega
              · iterate 1 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
              · iterate 2 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
            · have : l 3 ≤ 1 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · iterate 3 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
                · iterate 4 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · iterate 5 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
          · have : l 4 ≤ 0 := by omega
            interval_cases h4 : l 4
            · have : l 3 ≤ 0 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · iterate 6 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
                · iterate 7 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
        · have : l 5 ≤ 0 := by omega
          interval_cases h5 : l 5
          · have : l 4 ≤ 0 := by omega
            interval_cases h4 : l 4
            · have : l 3 ≤ 0 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 0 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 8 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 9 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
      · iterate 10 right
        left
        funext k
        fin_cases k <;> norm_num <;> omega
    · iterate 11 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | h) <;> norm_num at *

set_option maxHeartbeats 3200000 in
-- Pairwise kernel comparisons of the explicit multiplicity vectors.
set_option maxRecDepth 4096 in
theorem entries4_nodup : entries4.Nodup := by decide

def entries5 : List (Fin 12 → ℕ) :=
  [![0,0,0,3,0,0,0,0,0,0,0,0],
   ![0,0,1,1,1,0,0,0,0,0,0,0],
   ![0,1,0,0,2,0,0,0,0,0,0,0],
   ![0,0,2,0,0,1,0,0,0,0,0,0],
   ![0,1,0,1,0,1,0,0,0,0,0,0],
   ![1,0,0,0,1,1,0,0,0,0,0,0],
   ![0,0,0,0,0,2,0,0,0,0,0,0],
   ![0,1,1,0,0,0,1,0,0,0,0,0],
   ![1,0,0,1,0,0,1,0,0,0,0,0],
   ![0,0,0,0,1,0,1,0,0,0,0,0],
   ![0,2,0,0,0,0,0,1,0,0,0,0],
   ![1,0,1,0,0,0,0,1,0,0,0,0],
   ![0,0,0,1,0,0,0,1,0,0,0,0],
   ![1,1,0,0,0,0,0,0,1,0,0,0],
   ![0,0,1,0,0,0,0,0,1,0,0,0],
   ![2,0,0,0,0,0,0,0,0,1,0,0],
   ![0,1,0,0,0,0,0,0,0,1,0,0],
   ![1,0,0,0,0,0,0,0,0,0,1,0],
   ![0,0,0,0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 4800000 in
-- Enumerate the multiplicities of total weight 12 on at most three points.
set_option maxRecDepth 4096 in
theorem entries5_eq :
    (backgrounds 12).filter (fun l => (∑ i, l i) ≤ 3) = entries5.toFinset := by
  ext l
  rw [Finset.mem_filter, mem_backgrounds_iff, List.mem_toFinset]
  simp only [entries5, List.mem_cons, Fin.sum_univ_succ]
  constructor
  · intro h
    norm_num at h
    have : l 11 ≤ 1 := by omega
    interval_cases h11 : l 11
    · have : l 10 ≤ 1 := by omega
      interval_cases h10 : l 10
      · have : l 9 ≤ 1 := by omega
        interval_cases h9 : l 9
        · have : l 8 ≤ 1 := by omega
          interval_cases h8 : l 8
          · have : l 7 ≤ 1 := by omega
            interval_cases h7 : l 7
            · have : l 6 ≤ 1 := by omega
              interval_cases h6 : l 6
              · have : l 5 ≤ 2 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 2 := by omega
                  interval_cases h4 : l 4
                  · left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 1 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · have h3 : l 3 = 0 := by omega
                    have h2 : l 2 = 0 := by omega
                    iterate 2 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 4 ≤ 1 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · iterate 3 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                    · iterate 4 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                  · iterate 5 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · iterate 6 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have : l 5 ≤ 0 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 1 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · iterate 7 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                    · iterate 8 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                  · iterate 9 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
            · have : l 6 ≤ 0 := by omega
              interval_cases h6 : l 6
              · have : l 5 ≤ 0 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 0 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · iterate 10 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 11 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · iterate 12 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
          · have : l 7 ≤ 0 := by omega
            interval_cases h7 : l 7
            · have : l 6 ≤ 0 := by omega
              interval_cases h6 : l 6
              · have : l 5 ≤ 0 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 0 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 0 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · iterate 13 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 14 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
        · have : l 8 ≤ 0 := by omega
          interval_cases h8 : l 8
          · have : l 7 ≤ 0 := by omega
            interval_cases h7 : l 7
            · have : l 6 ≤ 0 := by omega
              interval_cases h6 : l 6
              · have : l 5 ≤ 0 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 0 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 0 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 0 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 15 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 16 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
      · iterate 17 right
        left
        funext k
        fin_cases k <;> norm_num <;> omega
    · iterate 18 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | h) <;> norm_num at *

set_option maxHeartbeats 3200000 in
-- Pairwise kernel comparisons of the explicit multiplicity vectors.
set_option maxRecDepth 4096 in
theorem entries5_nodup : entries5.Nodup := by decide

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
