import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDisplayRead

/-! A single enumeration realizes the length recursion descriptions on the entire cone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n r}

namespace Star

variable (B : BoundaryList S i L) (P : Star S.g i D)
variable {v : Fin D.components}

theorem exit_schedule {D : MulticurveCutData S.n 1} (P : Star S.g i D)
    (hc : D.boundaryCount (D.cuspVertex i) = 3) (j : Other L) (h : Paired (S := S) D i B j) :
    ∃ U : Enumeration D 1,
      Schedule S i D (exterior S.g j.val L ∘ LengthView.one.read) U := by
  have he (e : Fin 1) : P.far e = P.far 0 := congrArg _ (Subsingleton.elim e _)
  have hg : D.genus (P.far 0) = S.g := by have := P.one_outer 0 he; omega
  let T := P.single B hc 0 he (P.edgeList B j h)
  refine ⟨T.enumeration,T.initial,fun st x => ?_⟩
  dsimp only [T]
  rw [single_labels,edge_weights,hg]
  rfl

theorem return_schedule {D : MulticurveCutData S.n 2} (P : Star S.g i D)
    (hc : D.boundaryCount (D.cuspVertex i) = 3) (h : Outer (S := S) D i) :
    ∃ m, ∃ U : Enumeration D m,
      Schedule S i D (kindData S.g L (P.profile B) ∘ LengthView.two.read) U := by
  by_cases he : P.far 0 = P.far 1
  · have hg : D.genus (P.far 0) = S.g - 1 := by
      have := P.one_outer 0 (P.at_one he)
      omega
    let T := P.single B hc 0 (P.at_one he) (P.joinedList B h he)
    refine ⟨1,T.enumeration,T.initial,fun st x => ?_⟩
    dsimp only [T]
    rw [single_labels,joined_weights,hg,profile,dite_eq_left he]
    rfl
  have hg : D.genus (P.far 1) = S.g - D.genus (P.far 0) := by
    have := P.two_outer he
    omega
  let T := P.double B hc h he
  refine ⟨2,T.enumeration,T.initial,fun st x => ?_⟩
  dsimp only [T]
  rw [double_labels,hg,profile,dite_eq_right he]
  rfl

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
