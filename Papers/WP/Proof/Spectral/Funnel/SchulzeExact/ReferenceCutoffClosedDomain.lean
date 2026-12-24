import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffCommutator

/-! The original reference cutoff determines the commutator on the
entire true closed operator domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Spectral.SchulzeExact

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The fixed reference inverse transfers every point of the original
operator domain, with an exact expression for its commutator there. -/
theorem cutoff_closed_domain_commutator_from_reference
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (ξ : ℂ)
    (R₀ : H →L[ℂ] H) (T D : H →L[ℂ] K)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (hL₀ : ∀ u : A.domain, R₀ (A u - ξ • (u : H)) = (u : H))
    (hT : ∀ f : H, ∃ h : T (R₀ f) ∈ B.domain,
      B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(hR₀ f).choose⟩) + D f) :
    ∀ u : A.domain, ∃ h : T (u : H) ∈ B.domain,
      B ⟨T (u : H),h⟩ = T (A u) + D (A u - ξ • (u : H)) := by
  intro u
  let f := A u - ξ • (u : H)
  have h := hL₀ u
  change R₀ f = (u : H) at h
  obtain ⟨hDom,hG⟩ := hT f
  let hDom' : T (u : H) ∈ B.domain := h ▸ hDom
  have hEq : (⟨R₀ f,(hR₀ f).choose⟩ : A.domain) = u := Subtype.ext h
  have hEq' : (⟨T (R₀ f),hDom⟩ : B.domain) = ⟨T (u : H),hDom'⟩ :=
    Subtype.ext (congrArg T h)
  refine ⟨hDom',?_⟩
  rwa [hEq,hEq'] at hG

/-- The separated support identity for nested cutoffs passes through the
actual closed graphs. Its bounded expression uses the reference
commutator and the original compact graph, with no support requirement
on the reference inverse itself. -/
theorem separated_reference_defect_of_compact_graph
    (B : K →ₗ.[ℂ] K) (core : Submodule ℂ (K × K))
    (hCore : (B.graph : Set (K × K)) = closure (core : Set (K × K)))
    (ξ : ℂ) (U C : K →L[ℂ] H) (D : H →L[ℂ] K)
    (hOff : ∀ p ∈ core, D (U p.2 + C (p.2 - ξ • p.1) - ξ • U p.1) = 0) :
    ∀ v : B.domain, D (U (B v) + C (B v - ξ • (v : K)) - ξ • U (v : K)) = 0 := by
  let F (p : K × K) := D (U p.2 + C (p.2 - ξ • p.1) - ξ • U p.1)
  have hF : Continuous F := by
    exact D.continuous.comp (((U.continuous.comp continuous_snd).add
      (C.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))).sub
        (continuous_const.smul (U.continuous.comp continuous_fst)))
  have hClosed : IsClosed {p | F p = 0} := isClosed_eq hF continuous_const
  intro v
  have hMem : ((v : K),B v) ∈ B.graph := B.mem_graph v
  have hMem' : ((v : K),B v) ∈ closure (core : Set (K × K)) := hCore ▸ hMem
  exact closure_minimal hOff hClosed hMem'

end WP.V5.Spectral.SchulzeExact
