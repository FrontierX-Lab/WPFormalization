import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedClosedGraphCutoffs

/-! Exact preservation of the compact differential pair supplies the
separated original graph cutoff identity on the full model domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If the forward cutoff preserves each compact graph pair transported by
the reverse cutoff, then its commutator vanishes after reverse transport
on the entire model operator domain. -/
theorem nested_end_cutoff_support_of_compact_pairs
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (core : Submodule ℂ (E × E))
    (hCore : (B.graph : Set (E × E)) = closure (core : Set (E × E)))
    (ξ : ℂ) (T D : H →L[ℂ] E) (U C : E →L[ℂ] H)
    (hT : ∀ u : A.domain, ∃ h : T (u : H) ∈ B.domain,
      B ⟨T (u : H),h⟩ = T (A u) + D (A u - ξ • (u : H)))
    (hU : ∀ v : B.domain, ∃ h : U (v : E) ∈ A.domain,
      A ⟨U (v : E),h⟩ = U (B v) + C (B v - ξ • (v : E)))
    (hCompact : ∀ p ∈ core, ∃ q ∈ A.graph, q.1 = U p.1 ∧ (T q.1,T q.2) ∈ B.graph) :
    ∀ v : B.domain, D (A ⟨U (v : E),(hU v).choose⟩ - ξ • U (v : E)) = 0 := by
  have hClose (p : E × E) (hp : p ∈ core) :
      D (U p.2 + C (p.2-ξ • p.1) - ξ • U p.1) = 0 := by
    have hpGraph : p ∈ B.graph := by
      change p ∈ (B.graph : Set (E × E))
      rw [hCore]
      exact subset_closure hp
    obtain ⟨v,hv,hBv⟩ := B.mem_graph_iff.mp hpGraph
    obtain ⟨q,hq,hqU,hqBack⟩ := hCompact p hp
    obtain ⟨u,hu,hAu⟩ := A.mem_graph_iff.mp hq
    obtain ⟨v',hv',hBv'⟩ := B.mem_graph_iff.mp hqBack
    have hUVal : (⟨U (v : E),(hU v).choose⟩ : A.domain) = u := by
      apply Subtype.ext
      exact (congrArg U hv).trans (hqU.symm.trans hu.symm)
    have hTVal : (⟨T (u : H),(hT u).choose⟩ : B.domain) = v' := by
      apply Subtype.ext
      change T (u : H) = (v' : E)
      rw [hu,hv']
    have hC : U p.2 + C (p.2 - ξ • p.1) = A u := by
      have h := (hU v).choose_spec
      rw [hUVal,hBv,hv] at h
      exact h.symm
    have hT' := (hT u).choose_spec
    rw [hTVal,hBv',hAu] at hT'
    have hZero : D (q.2-ξ • (u : H)) = 0 := by
      have h₀ := congrArg (fun x => x - T q.2) hT'
      simpa only [sub_self,add_sub_cancel_left] using h₀.symm
    rw [hC,hAu,← hqU,← hu]
    exact hZero
  intro v
  have h := separated_reference_defect_of_compact_graph B core hCore ξ U C D hClose v
  rw [(hU v).choose_spec]
  exact h

end WP.V5.Spectral.SchulzeExact
