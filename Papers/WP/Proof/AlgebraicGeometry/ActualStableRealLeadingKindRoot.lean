import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSchedules

/-! Root valence and connectivity for the ordered two-cuff graph. -/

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

theorem root_valence (P : Star S.g i D) (h : Star.Outer (S := S) D i) :
    D.boundaryCount (D.cuspVertex i) = 3 := by
  let A := {j // D.cuspVertex j = D.cuspVertex i}
  let E := {e // D.edgeVertex e = D.cuspVertex i}
  have ha : Fintype.card A = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨i,rfl⟩,fun j => Subtype.ext ?_⟩
    exact (h j.val).mp j.property
  let f (e : Fin 2) : E := ⟨(e,P.side e),P.near e⟩
  have hf : Bijective f := by
    refine ⟨fun _ _ he => (Prod.mk.inj (Subtype.mk.inj he)).1,?_⟩
    rintro ⟨⟨e,t⟩,he⟩
    rcases Star.side_cases t (P.side e) with rfl|rfl
    · exact ⟨e,rfl⟩
    exact (P.outer e he).elim
  have he := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_fin] at he
  unfold MulticurveCutData.boundaryCount MulticurveCutData.Boundary
  rw [Fintype.card_sum,ha,← he]

theorem star_connected (c : Fin D.components)
    (h : ∀ e : Fin 2, D.edgeVertex (e,0) = c)
    (u : ∀ a, a = c ∨ ∃ e : Fin 2, D.edgeVertex (e,1) = a) :
    D.ConnectedWithin Finset.univ := by
  refine ⟨⟨c,Finset.mem_univ c⟩, fun a ha b hb => ?_⟩
  apply Relation.ReflTransGen.trans (b := c)
  · rcases u a with rfl|⟨e,he⟩
    · exact .refl
    exact .single ⟨ha,Finset.mem_univ _,e,.inr ⟨he,h e⟩⟩
  rcases u b with rfl|⟨e,he⟩
  · exact .refl
  exact .single ⟨Finset.mem_univ _,hb,e,.inl ⟨h e,he⟩⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
