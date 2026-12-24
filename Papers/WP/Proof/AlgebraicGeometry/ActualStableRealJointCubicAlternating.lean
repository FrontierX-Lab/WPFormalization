import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicResponse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreePrimitives

/-! Testing the degree of Liu–Pandharipande's alternating class at (g,r) = (3,2).
The top coefficient is read against the measured genus-three relations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.Analysis.DifferentialPolynomials

def altEight : ℝ :=
  ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * geometricPsi 3 [(i : ℤ),8 - (i : ℤ)]

theorem altEight_eq :
    altEight = 5 / 3 * (geometricPsi 3 [4,4] - 607/1451520) := by
  let P := topologicalPsiTheory
  obtain ⟨h7,h26,h35,h44,_⟩ := OnePointTop.three_primitives P
  obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := solved P (measured_rows P)
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect] at e
  have h08 := geometricPsi_string 3 [8] (by decide)
  have h17 := geometricPsi_dilaton 3 [7] (by decide)
  norm_num [Finset.sum_range_succ,single P 7,h7] at h08 h17
  have h26' := (six_values P).2.2.2.2.1.trans h26
  have flip (a b : ℤ) : geometricPsi 3 [a,b] = geometricPsi 3 [b,a] :=
    geometricPsi_symmetry 3 _ _ (List.Perm.swap _ _ [])
  norm_num [altEight,Finset.sum_range_succ,flip 8 0,flip 7 1,flip 6 2,flip 5 3]
  linarith only [h08,h17,h26',e,h35,h44]

theorem altEight_iff : altEight = 0 ↔ FourFour := by
  let P := topologicalPsiTheory
  obtain ⟨_,_,_,h44,_⟩ := OnePointTop.three_primitives P
  rw [altEight_eq,← agreement_iff_pivot P,agreement_iff_pair,h44]
  constructor <;> intro h <;> linarith

/-- Doubled non-loop terms in the degree-nine Hodge GRR expression on genus four. -/
def nonLoop : ℝ :=
  2 * geometricPsi 4 [10] - 2 * geometricPsi 1 [1] * geometricPsi 3 [7] +
    geometricPsi 2 [4] ^ 2

theorem nonLoop_zero : nonLoop = 0 := by
  let P := topologicalPsiTheory
  have h1 := WP.one_point P 1 (by decide)
  have h2 := WP.one_point P 2 (by decide)
  have h3 := WP.one_point P 3 (by decide)
  have h4 := WP.one_point P 4 (by decide)
  have e3 := Universal.single P 3 (by decide)
  have e4 := Universal.single P 4 (by decide)
  norm_num [pure,Nat.factorial] at h1 h2 h3 h4 e3 e4
  rw [nonLoop, Cutting.psi_through_two P (g := 1) (by decide),
    Cutting.psi_through_two P (g := 2) (by decide),e3,e4,h1,h2,h3,h4]
  norm_num

theorem genus_four_degree_iff : nonLoop + altEight = 0 ↔ FourFour := by
  rw [nonLoop_zero,zero_add,altEight_iff]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
