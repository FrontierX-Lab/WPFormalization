import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Hyperbolic

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsGeneratingPair
open Set Metric WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel.Axial

lemma continuous_parabolicA : Continuous parabolicA := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> change Continuous (fun w:ℝ=>_)
  all_goals dsimp only [parabolicA,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  all_goals fun_prop

lemma continuous_parabolicB : Continuous parabolicB := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> change Continuous (fun w:ℝ=>_)
  all_goals dsimp only [parabolicB,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  all_goals fun_prop

lemma continuous_generatingWord (n : ℕ) : Continuous (fun w:ℝ=>generatingWord w n) :=
  (continuous_parabolicA.pow n).mul continuous_parabolicB

/-- A single actual displacement budget for BOTH full generators at every
parameter in the compact physical waist window. No compact-chart, moment,
limit or desired displacement bound is an interface premise. -/
theorem compact_generating_pair_budget (d S : ℝ) :
    ∃C:ℝ,0<C ∧ ∀s∈Icc d S,∀n∈({2,3}:Set ℕ),
      dist UpperHalfPlane.I (generatingWord (2*Real.cosh (s/4)) n • UpperHalfPlane.I)≤C ∧
      translationLength (generatingWord (2*Real.cosh (s/4)) n)≤C := by
  let w:ℝ→ℝ:=fun s=>2*Real.cosh (s/4)
  have hw : Continuous w:=by fun_prop
  let D:ℝ→ℝ:=fun s=>dist UpperHalfPlane.I (generatingWord (w s) 2 • UpperHalfPlane.I)+
    dist UpperHalfPlane.I (generatingWord (w s) 3 • UpperHalfPlane.I)
  have hD : Continuous D:=by
    apply Continuous.add
    · exact continuous_const.dist (((continuous_generatingWord 2).comp hw).smul continuous_const)
    · exact continuous_const.dist (((continuous_generatingWord 3).comp hw).smul continuous_const)
  obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image hD.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro s hs n hn
  have hsum : D s≤M:=hM ⟨s,hs,rfl⟩
  have hd2 : dist UpperHalfPlane.I (generatingWord (w s) 2 • UpperHalfPlane.I)≤M := by
    have hn:=dist_nonneg (x:=UpperHalfPlane.I) (y:=generatingWord (w s) 3 • UpperHalfPlane.I)
    dsimp only [D] at hsum
    linarith
  have hd3 : dist UpperHalfPlane.I (generatingWord (w s) 3 • UpperHalfPlane.I)≤M := by
    have hn:=dist_nonneg (x:=UpperHalfPlane.I) (y:=generatingWord (w s) 2 • UpperHalfPlane.I)
    dsimp only [D] at hsum
    linarith
  have hd : dist UpperHalfPlane.I (generatingWord (w s) n • UpperHalfPlane.I) ≤ max 1 M := by
    rcases hn with rfl|rfl
    · exact hd2.trans (le_max_right _ _)
    · exact hd3.trans (le_max_right _ _)
  exact ⟨hd,(generating_word_period_le_displacement (w s) n UpperHalfPlane.I).trans hd⟩

end WP.V5.Stage1.PantsGeneratingPair
