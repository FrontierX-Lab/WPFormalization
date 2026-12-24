import Papers.WP.Proof.Statements.BoundaryDefinitions
import Papers.WP.Proof.Statements.IntersectionInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The fixed one-holed polynomial uses the original psi laws and finite coefficient transform. -/

noncomputable section
set_option autoImplicit false

open Finset
open scoped BigOperators

namespace WP.V5.GenuineChildCut.OneBoundary

open WP WP.External

open Classical in
private theorem one_holed_degree_tuples :
    degreeTuples 1 1 = {fun _ => 0,fun _ => 1} := by
  ext d
  have hsum : (∑ i : Fin 1, d i) = d 0 := Fin.sum_univ_one _
  constructor
  · intro hd
    have h := (mem_filter.mp hd).2
    rw [hsum] at h
    change d 0 ≤ 1 at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hz | ho
    · have e : d = fun _ => 0 := funext fun i => by simpa [Fin.eq_zero i] using hz
      simp [e]
    · have e : d = fun _ => 1 := funext fun i => by simpa [Fin.eq_zero i] using ho
      simp [e]
  · intro hd
    rcases mem_insert.mp hd with e | e
    · subst d
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(fun _ => 0),mem_univ _,rfl⟩,?_⟩
      norm_num [WP.dimension]
    · rw [mem_singleton] at e
      subst d
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(fun _ => 1),mem_univ _,rfl⟩,?_⟩
      norm_num [WP.dimension]

private theorem one_holed_bracket_zero (P : PsiTheory) :
    mixedBracket P 1 [0] = Real.pi ^ 2 / 12 := by
  have h := mixed_transform P 1 [0] (by decide) (by decide)
  rw [show deficit 1 [0] = 1 by decide] at h
  norm_num [backgrounds_one,backgroundDegrees,List.finRange_succ,pure,oddFactorial,
    Finset.prod_range_succ,Fin.prod_univ_one,psi_1_0_2] at h
  field_simp [Real.pi_ne_zero] at h
  linarith

private theorem one_holed_bracket_one (P : PsiTheory) :
    mixedBracket P 1 [1] = 1 / 2 := by
  have h := mixed_transform P 1 [1] (by decide) (by decide)
  rw [show deficit 1 [1] = 0 by decide] at h
  norm_num [backgrounds_zero,backgroundDegrees,pure,oddFactorial,
    Finset.prod_range_succ,Fin.prod_univ_one,P.base₁] at h
  linarith

open Classical in
/-- The fixed genus-one one-boundary numerical polynomial, independently
of any geometric volume interface. -/
theorem boundaryVolumeModel_one_holed (P : PsiTheory) (L : Fin 1 → ℝ) :
    boundaryVolumeModel P 1 1 L = Real.pi ^ 2 / 12 + L 0 ^ 2 / 48 := by
  unfold boundaryVolumeModel
  rw [one_holed_degree_tuples,sum_insert]
  · simp only [sum_singleton,List.ofFn_succ,List.ofFn_zero,Fin.prod_univ_one]
    rw [one_holed_bracket_zero,one_holed_bracket_one]
    norm_num
    ring
  · intro h
    have ev := congrFun (mem_singleton.mp h) (0 : Fin 1)
    norm_num at ev

end WP.V5.GenuineChildCut.OneBoundary
