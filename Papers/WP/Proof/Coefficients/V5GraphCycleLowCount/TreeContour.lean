import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.LeafContour

set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph

/-- A literal closed tree walk visits every vertex and each directed edge exactly once. -/
theorem tree_contour_exists {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.IsTree) : ∃ r : V,∃ p : G.Walk r r,
      (∀ x : V,x∈p.support) ∧ ∀ d : G.Dart,p.darts.count d=1 := by
  classical
  have hrec : ∀ n : ℕ,∀ (W : Type u) [Fintype W] [DecidableEq W],Fintype.card W=n →
      ∀ T : SimpleGraph W,T.IsTree → ∃ r : W,∃ p : T.Walk r r,
        (∀ x : W,x∈p.support) ∧ ∀ d : T.Dart,p.darts.count d=1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ hcard T hT
      by_cases hsub : Subsingleton W
      · have : Subsingleton W := hsub
        let r : W := Classical.choice hT.connected.nonempty
        refine ⟨r,Walk.nil,?_,?_⟩
        · intro x
          simp [Subsingleton.elim x r]
        · intro d
          exact (d.fst_ne_snd (Subsingleton.elim d.fst d.snd)).elim
      · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
        obtain ⟨w,hw⟩ := hT.exists_vert_degree_one_of_nontrivial
        let S : Set W := ({w}:Set W)ᶜ
        have hT0 : (T.induce S).IsTree :=
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hw,hT.isAcyclic.induce S⟩
        have hlt' : Fintype.card ↥S<Fintype.card W :=
          Fintype.card_subtype_lt (x:=w) (by simp [S])
        have hlt : Fintype.card ↥S<n := hlt'.trans_eq hcard
        obtain ⟨r,q,hcover,hcount⟩ := ih (Fintype.card ↥S) hlt S rfl (T.induce S) hT0
        obtain ⟨v,hwv,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
        obtain ⟨p,hp,hpc⟩ := extend_leaf_contour hwv (fun x hx => hu x hx) q hcover hcount
        exact ⟨r.val,p,hp,hpc⟩
  exact hrec (Fintype.card V) V rfl G hG

end WP.V5.CoefficientsVolume.GraphCycleLowCount
