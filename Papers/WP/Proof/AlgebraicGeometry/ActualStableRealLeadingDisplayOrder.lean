import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDisplay

/-! Enumerate the root first, then the one or two distinct outer chambers. -/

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

def pair (e : Fin r) (he : ∀ t, P.far t = P.far e) : Fin 2 ≃ Fin D.components :=
  Equiv.ofBijective ![D.cuspVertex i,P.far e] (by
    constructor
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [show P.far e ≠ D.cuspVertex i from P.outer e,
        show D.cuspVertex i ≠ P.far e from (P.outer e).symm]
    intro c
    obtain ⟨_|t,rfl⟩ := P.covers c
    · exact ⟨0,rfl⟩
    exact ⟨1,(he t).symm⟩)

def single (hc : D.boundaryCount (D.cuspVertex i) = 3)
    (e : Fin r) (he : ∀ t, P.far t = P.far e) (T : Listing B P (P.far e)) : Display B P 1 where
  index := P.pair e he
  initial := rfl
  count := hc
  child j := by
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact T

theorem single_child (hc : D.boundaryCount (D.cuspVertex i) = 3)
    (e : Fin r) (he : ∀ t, P.far t = P.far e) (T : Listing B P (P.far e)) :
    (P.single B hc e he T).child 0 = T := rfl

variable {D : MulticurveCutData S.n 2} (P : Star S.g i D)

def three (he : P.far 0 ≠ P.far 1) : Fin 3 ≃ Fin D.components :=
  Equiv.ofBijective ![D.cuspVertex i,P.far 0,P.far 1] (by
    constructor
    · intro a b
      have hp (e : Fin 2) : P.far e ≠ D.cuspVertex i := P.outer e
      fin_cases a <;> fin_cases b <;> simp [hp,(hp _).symm,he,he.symm]
    intro c
    obtain ⟨_|t,rfl⟩ := P.covers c
    · exact ⟨0,rfl⟩
    fin_cases t
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩)

def double (hc : D.boundaryCount (D.cuspVertex i) = 3)
    (h : Outer (S := S) D i) (he : P.far 0 ≠ P.far 1) : Display B P 2 where
  index := P.three he
  initial := rfl
  count := hc
  child := Fin.cases (P.leftList B he) fun j => by
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact P.rightList B h he

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
