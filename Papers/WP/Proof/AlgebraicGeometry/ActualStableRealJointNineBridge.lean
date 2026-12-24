import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineLower

/-! Two of the genus-four tests force the missing genus-three pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Descendant WP.Analysis.DifferentialPolynomials

theorem pair_implies_pivot (ha : test 8 [3]) (hb : test 8 [2, 2]) : Cubic.FourFour := by
  let P := topologicalPsiTheory
  have a : 9 * geometricPsi 4 [0,9,3] = boundary geometricPsi 4 [9,3] := by
    norm_num [test] at ha
    exact ha
  have b : 10 * geometricPsi 4 [0,9,2,2] = boundary geometricPsi 4 [9,2,2] := by
    norm_num [test] at hb
    exact hb
  have a' : 9 * P.psi 4 [0,9,3] = boundary P.psi 4 [9,3] := by
    have t := numerical_boundary P 4 (by decide) [9,3] (by norm_num)
    norm_num at t
    exact t
  have b' : 10 * P.psi 4 [0,9,2,2] = boundary P.psi 4 [9,2,2] := by
    have t := numerical_boundary P 4 (by decide) [9,2,2] (by norm_num)
    norm_num at t
    exact t
  obtain ⟨hl,hr⟩ := lower_pair P
  have hu := upper_pair P
  rw [← Cubic.agreement_iff_pivot P,Cubic.agreement_iff_pair]
  unfold defect at hl hr hu
  linarith only [a,b,a',b',hl,hr,hu]

theorem from_four_iff_ten : Cubic.FromFour ↔ Nine ∧ test 8 [2, 2] ∧ FromFive := by
  constructor
  · intro h
    refine ⟨nine_of_all h,?_,fun g m d hg hm hd hs _ => h g m d (by omega) hm hd hs⟩
    exact h 4 8 [2,2] (by decide) (by decide) (by norm_num) (by norm_num)
  rintro ⟨hn,hb,hf⟩
  have hp := pair_implies_pivot hn.1 hb
  exact (Cubic.higher_iff_pivot.mp (higher_iff.mpr ⟨hp,hn,hf⟩)).2

theorem higher_iff_from_four : Cutting.HigherBoundary ↔ Cubic.FromFour := by
  refine ⟨fun h => (Cubic.higher_iff_pivot.mp h).2,?_⟩
  intro h
  obtain ⟨hn,hb,_⟩ := from_four_iff_ten.mp h
  exact Cubic.higher_iff_pivot.mpr ⟨pair_implies_pivot hn.1 hb,h⟩

theorem higher_iff_ten : Cutting.HigherBoundary ↔ Nine ∧ test 8 [2, 2] ∧ FromFive :=
  higher_iff_from_four.trans from_four_iff_ten

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
