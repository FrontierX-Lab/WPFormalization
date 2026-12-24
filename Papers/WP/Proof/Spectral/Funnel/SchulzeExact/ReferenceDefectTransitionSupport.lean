import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain

/-! The bounded reference cutoff defect still has the exact output
support of the compact differential transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The exact differential commutator identifies the reference defect
on the image of every actual compact graph pair. -/
theorem reference_defect_value_on_graph_pair
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (ξ : ℂ)
    (T D : H →L[ℂ] E)
    (hT : ∀ u : A.domain, ∃ h : T (u : H) ∈ B.domain,
      B ⟨T (u : H),h⟩ = T (A u) + D (A u - ξ • (u : H)))
    (p : H × H) (p' : E × E) (hp : p ∈ A.graph) (hp' : p' ∈ B.graph)
    (hVal : p'.1 = T p.1) : D (p.2 - ξ • p.1) = p'.2 - T p.2 := by
  obtain ⟨u,hu,hu2⟩ := A.mem_graph_iff.mp hp
  obtain ⟨v,hv,hv2⟩ := B.mem_graph_iff.mp hp'
  have hEq : (⟨T (u : H),(hT u).choose⟩ : B.domain) = v :=
    Subtype.ext ((congrArg T hu).trans (hVal.symm.trans hv.symm))
  have h := (hT u).choose_spec
  rw [hEq,hv2,hu2,hu] at h
  rw [h]
  abel

/-- Support of the original compact graph defect passes through the
closed graph to the bounded reference defect on every original input. -/
theorem reference_defect_has_localized_range
    (A : H →ₗ.[ℂ] H) (core : Submodule ℂ (H × H))
    (hCore : (A.graph : Set (H × H)) = closure (core : Set (H × H)))
    (ξ : ℂ) (R₀ : H →L[ℂ] H) (D : H →L[ℂ] E) (J : E →L[ℂ] E)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (hSupport : ∀ p ∈ core, J (D (p.2 - ξ • p.1)) = D (p.2 - ξ • p.1)) :
    J.comp D = D := by
  let C := J.comp D - D
  let F (p : H × H) := C (p.2 - ξ • p.1)
  have hF : Continuous F := C.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst))
  have hClosed : IsClosed {p | F p = 0} := isClosed_eq hF continuous_const
  have hSub : (core : Set (H × H)) ⊆ {p | F p = 0} := by
    intro p hp
    exact sub_eq_zero.mpr (hSupport p hp)
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨h,hR⟩ := hR₀ f
  let u : A.domain := ⟨R₀ f,h⟩
  have hp : ((u : H),A u) ∈ closure (core : Set (H × H)) := hCore ▸ A.mem_graph u
  have hZero := closure_minimal hSub hClosed hp
  change C (A u - ξ • (u : H)) = 0 at hZero
  rw [show A u - ξ • (u : H) = f from hR] at hZero
  exact sub_eq_zero.mp hZero

end WP.V5.Spectral.SchulzeExact
