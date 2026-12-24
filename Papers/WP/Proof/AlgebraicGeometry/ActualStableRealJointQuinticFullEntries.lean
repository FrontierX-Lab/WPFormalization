import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Weight-nine and weight-twelve backgrounds with at most six parts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

def full4 : List (Fin 9 → ℕ) :=
  [![3,3,0,0,0,0,0,0,0],
   ![1,4,0,0,0,0,0,0,0],
   ![4,1,1,0,0,0,0,0,0],
   ![2,2,1,0,0,0,0,0,0],
   ![0,3,1,0,0,0,0,0,0],
   ![3,0,2,0,0,0,0,0,0],
   ![1,1,2,0,0,0,0,0,0],
   ![0,0,3,0,0,0,0,0,0],
   ![5,0,0,1,0,0,0,0,0],
   ![3,1,0,1,0,0,0,0,0],
   ![1,2,0,1,0,0,0,0,0],
   ![2,0,1,1,0,0,0,0,0],
   ![0,1,1,1,0,0,0,0,0],
   ![1,0,0,2,0,0,0,0,0],
   ![4,0,0,0,1,0,0,0,0],
   ![2,1,0,0,1,0,0,0,0],
   ![0,2,0,0,1,0,0,0,0],
   ![1,0,1,0,1,0,0,0,0],
   ![0,0,0,1,1,0,0,0,0],
   ![3,0,0,0,0,1,0,0,0],
   ![1,1,0,0,0,1,0,0,0],
   ![0,0,1,0,0,1,0,0,0],
   ![2,0,0,0,0,0,1,0,0],
   ![0,1,0,0,0,0,1,0,0],
   ![1,0,0,0,0,0,0,1,0],
   ![0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 18000000 in
-- Enumerate the multiplicities of total weight 9 on at most six points.
set_option maxRecDepth 8192 in
theorem full4_eq :
    (backgrounds 9).filter (fun l => (∑ i, l i) ≤ 6) = full4.toFinset := by
  ext l
  rw [Finset.mem_filter, mem_backgrounds_iff, List.mem_toFinset]
  simp only [full4, List.mem_cons, Fin.sum_univ_succ]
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
                  · omega
                  · omega
                  · omega
                  · left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 1 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 1 ≤ 3 := by omega
                  interval_cases h1 : l 1
                  · omega
                  · iterate 2 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 3 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 4 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 5 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 6 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · iterate 7 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 2 := by omega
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
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 11 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 12 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
              · have : l 2 ≤ 0 := by omega
                interval_cases h2 : l 2
                · iterate 13 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
            · have : l 3 ≤ 1 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 2 := by omega
                  interval_cases h1 : l 1
                  · iterate 14 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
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
          · have : l 4 ≤ 0 := by omega
            interval_cases h4 : l 4
            · have : l 3 ≤ 0 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 1 := by omega
                  interval_cases h1 : l 1
                  · iterate 19 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 20 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · iterate 21 right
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
                  · iterate 22 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 23 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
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
                · iterate 24 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
    · iterate 25 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | h) <;> norm_num at *

set_option maxHeartbeats 12000000 in
-- Pairwise kernel comparisons of the explicit multiplicity vectors.
set_option maxRecDepth 8192 in
theorem full4_nodup : full4.Nodup := by decide

def full5 : List (Fin 12 → ℕ) :=
  [![0,6,0,0,0,0,0,0,0,0,0,0],
   ![1,4,1,0,0,0,0,0,0,0,0,0],
   ![2,2,2,0,0,0,0,0,0,0,0,0],
   ![0,3,2,0,0,0,0,0,0,0,0,0],
   ![3,0,3,0,0,0,0,0,0,0,0,0],
   ![1,1,3,0,0,0,0,0,0,0,0,0],
   ![0,0,4,0,0,0,0,0,0,0,0,0],
   ![2,3,0,1,0,0,0,0,0,0,0,0],
   ![0,4,0,1,0,0,0,0,0,0,0,0],
   ![3,1,1,1,0,0,0,0,0,0,0,0],
   ![1,2,1,1,0,0,0,0,0,0,0,0],
   ![2,0,2,1,0,0,0,0,0,0,0,0],
   ![0,1,2,1,0,0,0,0,0,0,0,0],
   ![4,0,0,2,0,0,0,0,0,0,0,0],
   ![2,1,0,2,0,0,0,0,0,0,0,0],
   ![0,2,0,2,0,0,0,0,0,0,0,0],
   ![1,0,1,2,0,0,0,0,0,0,0,0],
   ![0,0,0,3,0,0,0,0,0,0,0,0],
   ![3,2,0,0,1,0,0,0,0,0,0,0],
   ![1,3,0,0,1,0,0,0,0,0,0,0],
   ![4,0,1,0,1,0,0,0,0,0,0,0],
   ![2,1,1,0,1,0,0,0,0,0,0,0],
   ![0,2,1,0,1,0,0,0,0,0,0,0],
   ![1,0,2,0,1,0,0,0,0,0,0,0],
   ![3,0,0,1,1,0,0,0,0,0,0,0],
   ![1,1,0,1,1,0,0,0,0,0,0,0],
   ![0,0,1,1,1,0,0,0,0,0,0,0],
   ![2,0,0,0,2,0,0,0,0,0,0,0],
   ![0,1,0,0,2,0,0,0,0,0,0,0],
   ![4,1,0,0,0,1,0,0,0,0,0,0],
   ![2,2,0,0,0,1,0,0,0,0,0,0],
   ![0,3,0,0,0,1,0,0,0,0,0,0],
   ![3,0,1,0,0,1,0,0,0,0,0,0],
   ![1,1,1,0,0,1,0,0,0,0,0,0],
   ![0,0,2,0,0,1,0,0,0,0,0,0],
   ![2,0,0,1,0,1,0,0,0,0,0,0],
   ![0,1,0,1,0,1,0,0,0,0,0,0],
   ![1,0,0,0,1,1,0,0,0,0,0,0],
   ![0,0,0,0,0,2,0,0,0,0,0,0],
   ![5,0,0,0,0,0,1,0,0,0,0,0],
   ![3,1,0,0,0,0,1,0,0,0,0,0],
   ![1,2,0,0,0,0,1,0,0,0,0,0],
   ![2,0,1,0,0,0,1,0,0,0,0,0],
   ![0,1,1,0,0,0,1,0,0,0,0,0],
   ![1,0,0,1,0,0,1,0,0,0,0,0],
   ![0,0,0,0,1,0,1,0,0,0,0,0],
   ![4,0,0,0,0,0,0,1,0,0,0,0],
   ![2,1,0,0,0,0,0,1,0,0,0,0],
   ![0,2,0,0,0,0,0,1,0,0,0,0],
   ![1,0,1,0,0,0,0,1,0,0,0,0],
   ![0,0,0,1,0,0,0,1,0,0,0,0],
   ![3,0,0,0,0,0,0,0,1,0,0,0],
   ![1,1,0,0,0,0,0,0,1,0,0,0],
   ![0,0,1,0,0,0,0,0,1,0,0,0],
   ![2,0,0,0,0,0,0,0,0,1,0,0],
   ![0,1,0,0,0,0,0,0,0,1,0,0],
   ![1,0,0,0,0,0,0,0,0,0,1,0],
   ![0,0,0,0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 18000000 in
-- Enumerate the multiplicities of total weight 12 on at most six points.
set_option maxRecDepth 8192 in
theorem full5_eq :
    (backgrounds 12).filter (fun l => (∑ i, l i) ≤ 6) = full5.toFinset := by
  ext l
  rw [Finset.mem_filter, mem_backgrounds_iff, List.mem_toFinset]
  simp only [full5, List.mem_cons, Fin.sum_univ_succ]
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
                  · have : l 3 ≤ 3 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 4 := by omega
                      interval_cases h2 : l 2
                      · left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 1 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 3 := by omega
                        interval_cases h1 : l 1
                        · omega
                        · omega
                        · iterate 2 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 3 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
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
                    · have : l 2 ≤ 2 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 4 := by omega
                        interval_cases h1 : l 1
                        · omega
                        · omega
                        · omega
                        · iterate 7 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 8 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · omega
                        · iterate 9 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 10 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 11 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 12 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 13 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 14 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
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
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 2 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 3 := by omega
                        interval_cases h1 : l 1
                        · omega
                        · omega
                        · iterate 18 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 19 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 20 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 21 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 22 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · iterate 23 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 24 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 25 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · iterate 26 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                  · have : l 3 ≤ 0 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 0 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 27 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 28 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                · have : l 4 ≤ 1 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 2 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 3 := by omega
                        interval_cases h1 : l 1
                        · omega
                        · iterate 29 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 30 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 31 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 32 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 33 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · iterate 34 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 0 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 35 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 36 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                  · have : l 3 ≤ 0 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 0 := by omega
                      interval_cases h2 : l 2
                      · iterate 37 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                · iterate 38 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have : l 5 ≤ 0 := by omega
                interval_cases h5 : l 5
                · have : l 4 ≤ 1 := by omega
                  interval_cases h4 : l 4
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 39 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 40 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 41 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 42 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 43 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 0 := by omega
                      interval_cases h2 : l 2
                      · iterate 44 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                  · iterate 45 right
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
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 46 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 47 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 48 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · iterate 49 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · iterate 50 right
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
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 51 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 52 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · iterate 53 right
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
                        · iterate 54 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 55 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
      · have : l 9 ≤ 0 := by omega
        interval_cases h9 : l 9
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
                      · iterate 56 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
    · iterate 57 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | h) <;> norm_num at *

set_option maxHeartbeats 12000000 in
-- Pairwise kernel comparisons of the explicit multiplicity vectors.
set_option maxRecDepth 8192 in
theorem full5_nodup : full5.Nodup := by decide

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
