import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSplitLists

/-! One simultaneous order for all physical lengths on each child. -/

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

structure Display (B : BoundaryList S i L) (P : Star S.g i D) (m : ℕ) where
  index : Fin (m+1) ≃ Fin D.components
  initial : index 0 = D.cuspVertex i
  count : D.boundaryCount (D.cuspVertex i) = 3
  child : ∀ j : Fin m, Listing B P (index j.succ)

namespace Display

variable {B P} {m : ℕ} (U : Display B P m)

theorem local_order (c : Fin D.components) :
    ∃ q : Equiv.Perm (Fin (D.boundaryCount c)),
      ∀ j : Fin m, U.index j.succ = c → ∀ x : PositiveLengths r,
        List.ofFn (inherited D c S.L x.val ∘ q.symm) = (U.child j).slots.map (weight B x) := by
  by_cases h : ∃ j : Fin m, U.index j.succ = c
  · obtain ⟨j,rfl⟩ := h
    refine ⟨(U.child j).order,fun k hk => ?_⟩
    obtain rfl := Fin.succ_injective _ (U.index.injective hk)
    exact (U.child k).order_eq
  exact ⟨Equiv.refl _,fun j hj => (h ⟨j,hj⟩).elim⟩

def enumeration : Enumeration D m where
  index := U.index
  root := 0
  genus := by rw [U.initial,P.zero]
  cuffs := by rw [U.initial,U.count]
  perm c := (U.local_order c).choose

variable (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

theorem lengths (x : PositiveLengths r) (j : Fin m) :
    List.ofFn (((U.enumeration.residual st S.L S.hp x).kids j).L) =
      (U.child j).slots.map (weight B x) := by
  change List.ofFn (inherited D (U.index ((0 : Fin (m+1)).succAbove j)) S.L x.val ∘
    (U.enumeration.perm _).symm) = _
  rw [Fin.succAbove_zero]
  exact (U.local_order _).choose_spec j rfl x

theorem genus (x : PositiveLengths r) (j : Fin m) :
    ((U.enumeration.residual st S.L S.hp x).kids j).g = D.genus (U.index j.succ) := by
  change D.genus (U.index ((0 : Fin (m+1)).succAbove j)) = _
  rw [Fin.succAbove_zero]

theorem labels (x : PositiveLengths r) :
    labelsOf (U.enumeration.residual st S.L S.hp x).kids x =
      ⟨List.ofFn x.val,List.ofFn fun j : Fin m =>
        (D.genus (U.index j.succ),(U.child j).slots.map (weight B x))⟩ := by
  simp only [labelsOf,U.genus st,U.lengths st]

end Display
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
