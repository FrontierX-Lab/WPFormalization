import Papers.WP.Proof.External.MulticurveCutIsomorphism

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CarrierCount
open WP.External
open scoped Classical

/-- ALL possible small distinguished star vertices of the original labelled
cut descriptor. No child is selected by a root-choice function. -/
def eligibleRoots {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ) : Finset (Fin D.components) :=
  Finset.univ.filter (fun c => 2*D.genus c+D.boundaryCount c ≤ M+2 ∧
    ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)

@[simp] theorem mem_eligibleRoots {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (c : Fin D.components) : c ∈ eligibleRoots D M ↔
      2*D.genus c+D.boundaryCount c ≤ M+2 ∧ ∀e : Fin r, ∃b : Fin 2, D.edgeVertex (e,b)=c := by
  simp only [eligibleRoots,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The entire star-root catalogue is unchanged by a WHOLE actual descriptor
isomorphism, including all original half-side flips and cusp labels. -/
theorem eligibleRoots_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (a : D.Isomorphism E) (M : ℕ) (c : Fin D.components) :
    a.vertexEquiv c ∈ eligibleRoots E M ↔ c ∈ eligibleRoots D M := by
  simp only [mem_eligibleRoots,←a.boundaryCount_eq c,a.genus_eq]
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨hc,fun e => ?_⟩
    obtain ⟨b,hb⟩ := hs e
    by_cases h : a.flip e
    · refine ⟨b.rev,a.vertexEquiv.injective ?_⟩
      have he := a.edge_eq e b.rev
      simp only [h,ite_true,Fin.rev_rev] at he
      exact he.trans hb
    · refine ⟨b,a.vertexEquiv.injective ?_⟩
      have he := a.edge_eq e b
      simp only [h] at he
      exact he.trans hb
  · rintro ⟨hc,hs⟩
    refine ⟨hc,fun e => ?_⟩
    obtain ⟨b,hb⟩ := hs e
    refine ⟨if a.flip e then b.rev else b,?_⟩
    exact (a.edge_eq e b).symm.trans (congrArg a.vertexEquiv hb)

theorem eligibleRoots_card_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (a : D.Isomorphism E) (M : ℕ) : (eligibleRoots D M).card=(eligibleRoots E M).card := by
  apply Finset.card_bij (fun c _ => a.vertexEquiv c)
  · intro c hc
    exact (eligibleRoots_isomorphism a M c).mpr hc
  · intro c _hc d _hd he
    exact a.vertexEquiv.injective he
  · intro d hd
    exact ⟨a.vertexEquiv.symm d,(eligibleRoots_isomorphism a M _).mp (by simpa using hd),by simp⟩

end WP.V5.Stage1.CarrierCount
