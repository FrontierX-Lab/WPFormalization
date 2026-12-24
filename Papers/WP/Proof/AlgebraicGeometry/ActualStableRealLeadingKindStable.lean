import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindRoot

/-! Nonvacancy detects stability before any geometric realization is chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n 2}

namespace Trinion

theorem stable_profile (B : BoundaryList S i L) (P : Star S.g i D)
    (h : Star.Outer (S := S) D i)
    (hk : ¬ vacant (kindData S.g L (P.profile B))) :
    ∀ c, WP.Stable (D.genus c) (D.boundaryCount c) := by
  intro c
  by_cases hc : c = D.cuspVertex i
  · rw [hc,root_valence P h,P.zero]
    decide
  obtain ⟨e,rfl⟩ := P.outer_cases hc
  let x := positiveOnes 2
  by_cases he : P.far 0 = P.far 1
  · rw [P.at_one he e]
    have hg : D.genus (P.far 0) = S.g - 1 := by
      have := P.one_outer 0 (P.at_one he)
      omega
    have hs := congrArg List.length (P.joined_weights B h he x)
    rw [List.length_map,Star.Listing.rank_count] at hs
    rw [hg,hs]
    by_contra hn
    apply hk
    rw [Star.profile,dite_eq_left he]
    intro t
    refine ⟨(S.g - 1, t.1 :: t.2 :: L),List.mem_cons_self,?_⟩
    exact hn
  have hg : D.genus (P.far 1) = S.g - D.genus (P.far 0) := by
    have := P.two_outer he
    omega
  rw [Star.profile,dite_eq_right he] at hk
  fin_cases e
  · have hs := congrArg List.length (P.left_weights B he x)
    rw [List.length_map,Star.Listing.rank_count] at hs
    change WP.Stable (D.genus (P.far 0)) (D.boundaryCount (P.far 0))
    rw [hs]
    by_contra hn
    apply hk
    intro t
    refine ⟨(D.genus (P.far 0),t.1 :: choose (P.mask B) L),List.mem_cons_self,?_⟩
    exact hn
  have hs := congrArg List.length (P.right_weights B h he x)
  rw [List.length_map,Star.Listing.rank_count] at hs
  change WP.Stable (D.genus (P.far 1)) (D.boundaryCount (P.far 1))
  rw [hs,hg]
  by_contra hn
  apply hk
  intro t
  refine ⟨(S.g - D.genus (P.far 0),t.2 :: choose (fun j => !P.mask B j) L),
    List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  exact hn

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
