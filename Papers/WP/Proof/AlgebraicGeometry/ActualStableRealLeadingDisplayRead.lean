import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDisplayOrder

/-! Exact genus and lengths of all residual factors, with the root omitted. -/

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

theorem single_labels (hc : D.boundaryCount (D.cuspVertex i) = 3)
    (e : Fin r) (he : ∀ t, P.far t = P.far e) (T : Listing B P (P.far e))
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths r) :
    labelsOf ((P.single B hc e he T).enumeration.residual st S.L S.hp x).kids x =
      ⟨List.ofFn x.val,[(D.genus (P.far e),T.slots.map (weight B x))]⟩ := by
  rw [Display.labels,List.ofFn_succ]
  rfl

variable {D : MulticurveCutData S.n 2} (P : Star S.g i D)

theorem double_labels (hc : D.boundaryCount (D.cuspVertex i) = 3)
    (h : Outer (S := S) D i) (he : P.far 0 ≠ P.far 1)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths 2) :
    labelsOf ((P.double B hc h he).enumeration.residual st S.L S.hp x).kids x =
      ⟨[x.val 0,x.val 1],[(D.genus (P.far 0),x.val 0 :: choose (P.mask B) L),
        (D.genus (P.far 1),x.val 1 :: choose (fun j => !P.mask B j) L)]⟩ := by
  rw [Display.labels,← P.left_weights B he x,← P.right_weights B h he x]
  rfl

end Star

structure Schedule {m : ℕ} (S : Fixed) (i : Fin S.n) (D : MulticurveCutData S.n r)
    (Y : PositiveLengths r → Description) (P : Enumeration D m) : Prop where
  root : P.index P.root = D.cuspVertex i
  lengths : ∀ (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths r),
    Y x = labelsOf (P.residual st S.L S.hp x).kids x

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
