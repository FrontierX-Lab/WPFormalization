import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarMap

/-! Euler characteristic determines the remaining genus after ordering the necks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable (P : Star g i D) (Q : Star g i E)

theorem iso_far (φ : D.Isomorphism E) (e : Fin r) : φ.vertexEquiv (P.far e) = Q.far e := by
  unfold far
  rw [φ.edge_eq]
  rcases Q.end_cases e (if φ.flip e then (P.side e).rev.rev else (P.side e).rev) with he|he
  · rw [← φ.cusp_eq,← φ.edge_eq] at he
    exact (P.outer e (φ.vertexEquiv.injective he)).elim
  exact he

include P in
theorem genus_eq {A : Type} [Fintype A] {f : A → Fin D.components}
    (hb : Bijective f) : (∑ c, D.genus (f c)) + r + 1 = g + Fintype.card A := by
  have h := Fintype.card_congr (Equiv.ofBijective f hb)
  rw [Fintype.card_fin] at h
  have he : (∑ c, D.genus (f c)) = ∑ c, D.genus c := Equiv.sum_comp (Equiv.ofBijective f hb) D.genus
  rw [h,he]
  exact P.euler

theorem one_outer (e : Fin r) (h : ∀ f, P.far f = P.far e) :
    D.genus (P.far e) + r = g + 1 := by
  let f := fun t : Bool => cond t (D.cuspVertex i) (P.far e)
  have hb : Bijective f := by
    constructor
    · rintro (_|_) (_|_) <;> simp [f,show P.far e ≠ _ from P.outer e,
        show D.cuspVertex i ≠ P.far e from (P.outer e).symm]
    intro b
    obtain ⟨_|t,rfl⟩ := P.covers b
    · exact ⟨true,rfl⟩
    exact ⟨false,(h t).symm⟩
  have hu := P.genus_eq hb
  simp [f,P.zero] at hu
  omega

theorem two_outer {D : MulticurveCutData n 2} (P : Star g i D) (h : P.far 0 ≠ P.far 1) :
    D.genus (P.far 0) + D.genus (P.far 1) = g := by
  have hb : Bijective P.atNode := by
    refine ⟨?_,P.covers⟩
    rintro (_|x) (_|y)
    · exact fun _ => rfl
    · exact fun e => ((P.outer _).symm e).elim
    · exact fun e => (P.outer _ e).elim
    intro he
    change P.far x = P.far y at he
    fin_cases x <;> fin_cases y
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    rfl
  have hu := P.genus_eq hb
  simp [Fintype.sum_option,Fin.sum_univ_two,atNode,P.zero] at hu
  omega

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
