import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindJoined
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindStable

/-! Every nonvacant ordered return has a stable connected labelled graph. -/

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

theorem graph_of_kind (hg : 2 ≤ S.g) (B : BoundaryList S i L) (k : Kind S.g L) :
    ∃ (D : MulticurveCutData S.n 2) (T : Star S.g i D),
      Star.Outer (S := S) D i ∧ T.profile B = k := by
  rcases k with _|⟨g,A⟩
  · exact ⟨_,joined_kind B hg⟩
  exact ⟨_,split_kind B g A⟩

theorem kind_graph (hg : 2 ≤ S.g) (B : BoundaryList S i L)
    (k : Kind S.g L) (hk : ¬ vacant (kindData S.g L k)) :
    ∃ (D : MulticurveCutData S.n 2) (T : Star S.g i D),
      (∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) ∧
      D.boundaryCount (D.cuspVertex i) = 3 ∧ T.profile B = k := by
  obtain ⟨D,P,h,rfl⟩ := graph_of_kind hg B k
  exact ⟨D,P,stable_profile B P h hk,root_valence P h,rfl⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
