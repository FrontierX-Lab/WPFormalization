import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineEntries

/-! The complete list of backgrounds with total excess twelve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

def entries : List (Fin 12 → ℕ) :=
  [![12,0,0,0,0,0,0,0,0,0,0,0],
   ![10,1,0,0,0,0,0,0,0,0,0,0],
   ![9,0,1,0,0,0,0,0,0,0,0,0],
   ![8,2,0,0,0,0,0,0,0,0,0,0],
   ![8,0,0,1,0,0,0,0,0,0,0,0],
   ![7,1,1,0,0,0,0,0,0,0,0,0],
   ![7,0,0,0,1,0,0,0,0,0,0,0],
   ![6,3,0,0,0,0,0,0,0,0,0,0],
   ![6,1,0,1,0,0,0,0,0,0,0,0],
   ![6,0,2,0,0,0,0,0,0,0,0,0],
   ![6,0,0,0,0,1,0,0,0,0,0,0],
   ![5,2,1,0,0,0,0,0,0,0,0,0],
   ![5,1,0,0,1,0,0,0,0,0,0,0],
   ![5,0,1,1,0,0,0,0,0,0,0,0],
   ![5,0,0,0,0,0,1,0,0,0,0,0],
   ![4,4,0,0,0,0,0,0,0,0,0,0],
   ![4,2,0,1,0,0,0,0,0,0,0,0],
   ![4,1,2,0,0,0,0,0,0,0,0,0],
   ![4,1,0,0,0,1,0,0,0,0,0,0],
   ![4,0,1,0,1,0,0,0,0,0,0,0],
   ![4,0,0,2,0,0,0,0,0,0,0,0],
   ![4,0,0,0,0,0,0,1,0,0,0,0],
   ![3,3,1,0,0,0,0,0,0,0,0,0],
   ![3,2,0,0,1,0,0,0,0,0,0,0],
   ![3,1,1,1,0,0,0,0,0,0,0,0],
   ![3,1,0,0,0,0,1,0,0,0,0,0],
   ![3,0,3,0,0,0,0,0,0,0,0,0],
   ![3,0,1,0,0,1,0,0,0,0,0,0],
   ![3,0,0,1,1,0,0,0,0,0,0,0],
   ![3,0,0,0,0,0,0,0,1,0,0,0],
   ![2,5,0,0,0,0,0,0,0,0,0,0],
   ![2,3,0,1,0,0,0,0,0,0,0,0],
   ![2,2,2,0,0,0,0,0,0,0,0,0],
   ![2,2,0,0,0,1,0,0,0,0,0,0],
   ![2,1,1,0,1,0,0,0,0,0,0,0],
   ![2,1,0,2,0,0,0,0,0,0,0,0],
   ![2,1,0,0,0,0,0,1,0,0,0,0],
   ![2,0,2,1,0,0,0,0,0,0,0,0],
   ![2,0,1,0,0,0,1,0,0,0,0,0],
   ![2,0,0,1,0,1,0,0,0,0,0,0],
   ![2,0,0,0,2,0,0,0,0,0,0,0],
   ![2,0,0,0,0,0,0,0,0,1,0,0],
   ![1,4,1,0,0,0,0,0,0,0,0,0],
   ![1,3,0,0,1,0,0,0,0,0,0,0],
   ![1,2,1,1,0,0,0,0,0,0,0,0],
   ![1,2,0,0,0,0,1,0,0,0,0,0],
   ![1,1,3,0,0,0,0,0,0,0,0,0],
   ![1,1,1,0,0,1,0,0,0,0,0,0],
   ![1,1,0,1,1,0,0,0,0,0,0,0],
   ![1,1,0,0,0,0,0,0,1,0,0,0],
   ![1,0,2,0,1,0,0,0,0,0,0,0],
   ![1,0,1,2,0,0,0,0,0,0,0,0],
   ![1,0,1,0,0,0,0,1,0,0,0,0],
   ![1,0,0,1,0,0,1,0,0,0,0,0],
   ![1,0,0,0,1,1,0,0,0,0,0,0],
   ![1,0,0,0,0,0,0,0,0,0,1,0],
   ![0,6,0,0,0,0,0,0,0,0,0,0],
   ![0,4,0,1,0,0,0,0,0,0,0,0],
   ![0,3,2,0,0,0,0,0,0,0,0,0],
   ![0,3,0,0,0,1,0,0,0,0,0,0],
   ![0,2,1,0,1,0,0,0,0,0,0,0],
   ![0,2,0,2,0,0,0,0,0,0,0,0],
   ![0,2,0,0,0,0,0,1,0,0,0,0],
   ![0,1,2,1,0,0,0,0,0,0,0,0],
   ![0,1,1,0,0,0,1,0,0,0,0,0],
   ![0,1,0,1,0,1,0,0,0,0,0,0],
   ![0,1,0,0,2,0,0,0,0,0,0,0],
   ![0,1,0,0,0,0,0,0,0,1,0,0],
   ![0,0,4,0,0,0,0,0,0,0,0,0],
   ![0,0,2,0,0,1,0,0,0,0,0,0],
   ![0,0,1,1,1,0,0,0,0,0,0,0],
   ![0,0,1,0,0,0,0,0,1,0,0,0],
   ![0,0,0,3,0,0,0,0,0,0,0,0],
   ![0,0,0,1,0,0,0,1,0,0,0,0],
   ![0,0,0,0,1,0,1,0,0,0,0,0],
   ![0,0,0,0,0,2,0,0,0,0,0,0],
   ![0,0,0,0,0,0,0,0,0,0,0,1]]

set_option maxHeartbeats 26000000 in
-- Enumerate the multiplicities in weight twelve.
set_option maxRecDepth 16384 in
theorem backgrounds_twelve : backgrounds 12 = entries.toFinset := by
  ext l
  rw [mem_backgrounds_iff, List.mem_toFinset]
  simp only [entries, List.mem_cons, Fin.sum_univ_succ]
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
                      · have : l 1 ≤ 6 := by omega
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
                        · iterate 30 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 56 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 4 := by omega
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
                        · iterate 42 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 3 := by omega
                        interval_cases h1 : l 1
                        · iterate 9 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 17 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 32 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 58 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 26 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 46 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have h1 : l 1 = 0 := by omega
                        iterate 68 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 2 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 4 := by omega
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
                        · iterate 31 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 57 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 13 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 24 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 44 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 37 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 63 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 20 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 35 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 61 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have h1 : l 1 = 0 := by omega
                        iterate 51 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have h2 : l 2 = 0 := by omega
                      have h1 : l 1 = 0 := by omega
                      iterate 72 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                  · have : l 3 ≤ 1 := by omega
                    interval_cases h3 : l 3
                    · have : l 2 ≤ 2 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 3 := by omega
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
                        · iterate 43 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 2 := by omega
                        interval_cases h1 : l 1
                        · iterate 19 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 34 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 60 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have h1 : l 1 = 0 := by omega
                        iterate 50 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have : l 2 ≤ 1 := by omega
                      interval_cases h2 : l 2
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 28 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 48 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have h1 : l 1 = 0 := by omega
                        iterate 70 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                  · have h3 : l 3 = 0 := by omega
                    have h2 : l 2 = 0 := by omega
                    have : l 1 ≤ 1 := by omega
                    interval_cases h1 : l 1
                    · iterate 40 right
                      left
                      funext k
                      fin_cases k <;> norm_num <;> omega
                    · iterate 66 right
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
                        · iterate 10 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 18 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 33 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 59 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have : l 1 ≤ 1 := by omega
                        interval_cases h1 : l 1
                        · iterate 27 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                        · iterate 47 right
                          left
                          funext k
                          fin_cases k <;> norm_num <;> omega
                      · have h1 : l 1 = 0 := by omega
                        iterate 69 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have h2 : l 2 = 0 := by omega
                      have : l 1 ≤ 1 := by omega
                      interval_cases h1 : l 1
                      · iterate 39 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 65 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                  · have h3 : l 3 = 0 := by omega
                    have h2 : l 2 = 0 := by omega
                    have h1 : l 1 = 0 := by omega
                    iterate 54 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have h4 : l 4 = 0 := by omega
                  have h3 : l 3 = 0 := by omega
                  have h2 : l 2 = 0 := by omega
                  have h1 : l 1 = 0 := by omega
                  iterate 75 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have h5 : l 5 = 0 := by omega
                have : l 4 ≤ 1 := by omega
                interval_cases h4 : l 4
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
                      · iterate 25 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 45 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                    · have : l 1 ≤ 1 := by omega
                      interval_cases h1 : l 1
                      · iterate 38 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                      · iterate 64 right
                        left
                        funext k
                        fin_cases k <;> norm_num <;> omega
                  · have h2 : l 2 = 0 := by omega
                    have h1 : l 1 = 0 := by omega
                    iterate 53 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have h3 : l 3 = 0 := by omega
                  have h2 : l 2 = 0 := by omega
                  have h1 : l 1 = 0 := by omega
                  iterate 74 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
            · have h6 : l 6 = 0 := by omega
              have h5 : l 5 = 0 := by omega
              have h4 : l 4 = 0 := by omega
              have : l 3 ≤ 1 := by omega
              interval_cases h3 : l 3
              · have : l 2 ≤ 1 := by omega
                interval_cases h2 : l 2
                · have : l 1 ≤ 2 := by omega
                  interval_cases h1 : l 1
                  · iterate 21 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 36 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                  · iterate 62 right
                    left
                    funext k
                    fin_cases k <;> norm_num <;> omega
                · have h1 : l 1 = 0 := by omega
                  iterate 52 right
                  left
                  funext k
                  fin_cases k <;> norm_num <;> omega
              · have h2 : l 2 = 0 := by omega
                have h1 : l 1 = 0 := by omega
                iterate 73 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
          · have h7 : l 7 = 0 := by omega
            have h6 : l 6 = 0 := by omega
            have h5 : l 5 = 0 := by omega
            have h4 : l 4 = 0 := by omega
            have h3 : l 3 = 0 := by omega
            have : l 2 ≤ 1 := by omega
            interval_cases h2 : l 2
            · have : l 1 ≤ 1 := by omega
              interval_cases h1 : l 1
              · iterate 29 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
              · iterate 49 right
                left
                funext k
                fin_cases k <;> norm_num <;> omega
            · have h1 : l 1 = 0 := by omega
              iterate 71 right
              left
              funext k
              fin_cases k <;> norm_num <;> omega
        · have h8 : l 8 = 0 := by omega
          have h7 : l 7 = 0 := by omega
          have h6 : l 6 = 0 := by omega
          have h5 : l 5 = 0 := by omega
          have h4 : l 4 = 0 := by omega
          have h3 : l 3 = 0 := by omega
          have h2 : l 2 = 0 := by omega
          have : l 1 ≤ 1 := by omega
          interval_cases h1 : l 1
          · iterate 41 right
            left
            funext k
            fin_cases k <;> norm_num <;> omega
          · iterate 67 right
            left
            funext k
            fin_cases k <;> norm_num <;> omega
      · have h9 : l 9 = 0 := by omega
        have h8 : l 8 = 0 := by omega
        have h7 : l 7 = 0 := by omega
        have h6 : l 6 = 0 := by omega
        have h5 : l 5 = 0 := by omega
        have h4 : l 4 = 0 := by omega
        have h3 : l 3 = 0 := by omega
        have h2 : l 2 = 0 := by omega
        have h1 : l 1 = 0 := by omega
        iterate 55 right
        left
        funext k
        fin_cases k <;> norm_num <;> omega
    · have h10 : l 10 = 0 := by omega
      have h9 : l 9 = 0 := by omega
      have h8 : l 8 = 0 := by omega
      have h7 : l 7 = 0 := by omega
      have h6 : l 6 = 0 := by omega
      have h5 : l 5 = 0 := by omega
      have h4 : l 4 = 0 := by omega
      have h3 : l 3 = 0 := by omega
      have h2 : l 2 = 0 := by omega
      have h1 : l 1 = 0 := by omega
      iterate 76 right
      left
      funext k
      fin_cases k <;> norm_num <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | h) <;>
      norm_num at *

set_option maxHeartbeats 7500000 in
-- Reduce equality of the concrete vectors in the finite listing.
set_option maxRecDepth 16384 in
theorem entries_nodup : entries.Nodup := by
  decide

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis
