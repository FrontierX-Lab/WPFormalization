import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Nine actual genus-four gluing tests as linear relations on the primitive pairings. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Descendant WP.Analysis.DifferentialPolynomials

def test (m : ℤ) (d : List ℤ) : Prop :=
  let L := (m + 1) :: d
  (2 * (4 : ℝ) + L.length - 1) * geometricPsi 4 (0 :: L) = boundary geometricPsi 4 L

def Nine : Prop :=
  test 8 [3] ∧
  test 7 [4] ∧
  test 7 [3,2] ∧
  test 6 [4,2] ∧
  test 6 [3,3] ∧
  test 6 [3,2,2] ∧
  test 5 [4,3] ∧
  test 5 [3,3,2] ∧
  test 5 [3,2,2,2]

theorem nine_of_all (h : Cubic.FromFour) : Nine := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply h 4 _ _ (by decide) <;> norm_num

def System (v : List ℕ → ℝ) : Prop :=
  v [3,8] + v [2,9] = 0 ∧
  v [4,7] + v [3,8] = 0 ∧
  v [2,3,7] + v [2,2,8] + 8 * v [3,8] = 0 ∧
  v [2,4,6] + v [2,3,7] + 8 * v [4,7] = 0 ∧
  v [3,3,6] + 2 * v [2,3,7] = 0 ∧
  v [2,2,3,6] + v [2,2,2,7] + 18 * v [2,3,7] = 0 ∧
  v [3,4,5] + v [3,3,6] + v [2,4,6] = 0 ∧
  v [2,3,3,5] + 2 * v [2,2,3,6] + 9 * v [3,3,6] = 0 ∧
  v [2,2,2,3,5] + v [2,2,2,2,6] + 30 * v [2,2,3,6] = 0

def Fixed (v : List ℕ → ℝ) : Prop :=
  v [2,2,2,2,2,2,2,2,2] = 0 ∧
  v [2,2,2,2,2,2,2,3] = 0 ∧
  v [2,2,2,2,2,2,4] = 0 ∧
  v [2,2,2,2,2,3,3] = 0 ∧
  v [2,9] = 0 ∧
  v [10] = 0

theorem fixed (P : PsiTheory) : Fixed (signed P 4) := by
  obtain ⟨a,b,c,d⟩ := Universal.top_four P 4 (by decide)
  have he (v : List ℤ) (k : ℕ) :
      (List.replicate k 2 ++ v).Perm (v ++ List.replicate k 2) := List.perm_append_comm
  refine ⟨sub_eq_zero.mpr a,sub_eq_zero.mpr (use_permutation P (he [3] 7) b),
    sub_eq_zero.mpr (use_permutation P (he [4] 6) c),
    sub_eq_zero.mpr (use_permutation P (he [3,3] 5) d),sub_eq_zero.mpr ?_,sub_eq_zero.mpr ?_⟩
  · exact Universal.pair P 4 (by decide)
  · exact Universal.single P 4 (by decide)

variable (P : PsiTheory)

private theorem read (h : Cubic.FourFour) (m : ℤ) (d : List ℤ) (he : test m d)
    (hp : ∀ i ∈ m :: d, 2 ≤ i) :
    ∑ i ∈ Finset.range ((m+1)::d).length,
      defect P 4 (((m+1)::d).set i (((m+1)::d)[i]! - 1)) = 0 := by
  have hl : Lower P 4 := fun j hj => congrFun
    (Cubic.psi_through_three P ((Cubic.agreement_iff_pivot P).mpr h) (g := j) (by omega))
  have hk : ∀ i ∈ (m+1)::d, 2 ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|ht
    · have := hp m List.mem_cons_self
      omega
    exact hp i (List.mem_cons_of_mem _ ht)
  let L := (m+1) :: d
  have hs : Stable 4 L.length := by unfold Stable; omega
  simp only [defect,Finset.sum_sub_distrib]
  rw [← geometricPsi_string 4 L hs,← P.string 4 L hs,sub_eq_zero]
  have hq : 2 * (4 : ℝ) + L.length - 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) L.length]
  apply mul_left_cancel₀ hq
  exact he.trans ((lower_boundary P 4 (by decide) hl L).trans
    (numerical_boundary P 4 (by decide) L hk).symm)

private theorem move (d e : List ℤ) (h : d.Perm (1 :: e)) :
    defect P 4 d = (6 + (e.length : ℝ)) * defect P 4 e := by
  have hs : Stable 4 e.length := by unfold Stable; omega
  rw [defect_perm P 4 d _ h,defect,defect,geometricPsi_dilaton 4 _ hs,P.dilaton 4 _ hs]
  ring

theorem system (h : Cubic.FourFour) (hs : Nine) : System (signed P 4) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e := read P h 8 [3] h0 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [8,3] [3,8] (by decide),
      defect_perm P 4 [9,2] [2,9] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 7 [4] h1 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [7,4] [4,7] (by decide),
      defect_perm P 4 [8,3] [3,8] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 7 [3,2] h2 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [7,3,2] [2,3,7] (by decide),
      defect_perm P 4 [8,2,2] [2,2,8] (by decide),
      move P [8,3,1] [3,8] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 6 [4,2] h3 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [6,4,2] [2,4,6] (by decide),
      defect_perm P 4 [7,3,2] [2,3,7] (by decide),
      move P [7,4,1] [4,7] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 6 [3,3] h4 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [6,3,3] [3,3,6] (by decide),
      defect_perm P 4 [7,2,3] [2,3,7] (by decide),
      defect_perm P 4 [7,3,2] [2,3,7] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 6 [3,2,2] h5 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [6,3,2,2] [2,2,3,6] (by decide),
      defect_perm P 4 [7,2,2,2] [2,2,2,7] (by decide),
      move P [7,3,1,2] [2,3,7] (by decide),
      move P [7,3,2,1] [2,3,7] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 5 [4,3] h6 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [5,4,3] [3,4,5] (by decide),
      defect_perm P 4 [6,3,3] [3,3,6] (by decide),
      defect_perm P 4 [6,4,2] [2,4,6] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 5 [3,3,2] h7 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [5,3,3,2] [2,3,3,5] (by decide),
      defect_perm P 4 [6,2,3,2] [2,2,3,6] (by decide),
      defect_perm P 4 [6,3,2,2] [2,2,3,6] (by decide),
      move P [6,3,3,1] [3,3,6] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]
  · have e := read P h 5 [3,2,2,2] h8 (by norm_num)
    norm_num [Finset.sum_range_succ] at e
    rw [
      defect_perm P 4 [5,3,2,2,2] [2,2,2,3,5] (by decide),
      defect_perm P 4 [6,2,2,2,2] [2,2,2,2,6] (by decide),
      move P [6,3,1,2,2] [2,2,3,6] (by decide),
      move P [6,3,2,1,2] [2,2,3,6] (by decide),
      move P [6,3,2,2,1] [2,2,3,6] (by decide)] at e
    norm_num [signed] at e ⊢
    linarith only [e]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
