import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroSeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutKappa
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume

/-! DVV and all finite boundary lengths through genus two on the measured family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem actual_dvv_through_two {g : ℕ} (hg : g ≤ 2)
    (pivot : ℕ) (d : List ℤ) (h : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  have hs := OnePoint.actual_seed
  rcases hg.eq_or_lt with rfl|hlt
  · exact Descendant.dvv_iff_integrals.mpr hs pivot d h hc
  rw [Descendant.agree_through_two hs hg, topologicalPsiTheory.dvv g pivot d h hc]
  rw [dvvRHS, dvvRHS]
  simp only [Descendant.agree_through_two hs hg,
    Descendant.agree_through_two hs (show g-1 ≤ 2 by omega)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hjg : j ≤ g := Finset.mem_range_succ_iff.mp hj
  rw [Descendant.agree_through_two hs (hjg.trans hg),
    Descendant.agree_through_two hs ((Nat.sub_le g j).trans hg)]

variable {g n : ℕ}

theorem psi_through_two (P : PsiTheory) (hg : g ≤ 2) : geometricPsi g = P.psi g := by
  rw [P.eq_of_unique topologicalPsiTheory]
  funext d
  rcases hg.eq_or_lt with rfl|hlt
  · exact Descendant.agree_two OnePoint.actual_seed d
  exact Descendant.lower_two g hlt d

theorem kappa_of_agreement (P : PsiTheory) (hp : geometricPsi g = P.psi g) (d : List ℕ) :
    geometricKappaSum g d = kappaPsiSum P g d := by
  unfold geometricKappaSum
  rw [hp]
  rfl

theorem bracket_of_agreement (P : WP.PsiTheory) (hp : geometricPsi g = P.psi g) (d : Fin n → ℕ)
    (h : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    geometricBracket (cohomologyData g n) d = WP.mixedBracket P g (List.ofFn d) := by
  have hm := mixed_transform P g (List.ofFn d)
    (by simpa only [List.length_ofFn] using h)
    (by simpa only [List.sum_ofFn,List.length_ofFn] using hd)
  have hd₀ : (4 : ℝ) ^ (List.ofFn d).sum * (2 * Real.pi ^ 2) ^ WP.deficit g (List.ofFn d)
      ≠ 0 := by positivity
  have he := (div_eq_iff hd₀).mp hm
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,List.sum_ofFn] at he
  rw [coeff_scale,coeff_kappa d h hd,kappa_of_agreement P hp,he,kappaPsiSum]
  ring

theorem value_of_agreement (P : WP.PsiTheory) (hp : geometricPsi g = P.psi g)
    (h : WP.Stable g n) (L : Fin n → ℝ) :
    boundaryValue g n L = WP.boundaryVolumeModel P g n L := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [bracket_of_agreement P hp d h ((WP.mem_degreeTuples_iff _ _ _).mp hd)]


theorem measured_of_agreement (P : PsiTheory) (hp : geometricPsi g = P.psi g)
    (hs : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Subsingleton.elim L 0]
    exact (actual_closed_pairing g (by unfold WP.Stable at hs; omega)).trans
      (closed_value g hs).symm
  exact (Numerical.volume P hn hs L hL).trans (value_of_agreement P hp hs L).symm

theorem actual_volume_through_two (hg : g ≤ 2) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  measured_of_agreement topologicalPsiTheory (psi_through_two _ hg) hs L hL

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
