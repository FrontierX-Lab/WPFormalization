import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain

/-! The actual separated graph comparison factors through the bounded
cutoff commutators at the genuine fixed negative inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The separated end comparison uses the two bounded reference defects
and the actual interior resolvent. The outer support is checked on the
true graph; it is absent from the reference inverse itself. -/
theorem separated_relative_resolvent_from_bounded_reference
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (ξ β : ℂ)
    (R₀ R : H →L[ℂ] H) (S₀ S χ : E →L[ℂ] E)
    (T D : H →L[ℂ] E) (U C : E →L[ℂ] H)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (hLeftR₀ : ∀ u : A.domain, R₀ (A u - ξ • (u : H)) = (u : H))
    (hS₀ : ∀ f : E, ∃ h : S₀ f ∈ B.domain, B ⟨S₀ f,h⟩ - ξ • S₀ f = f)
    (hLeftS₀ : ∀ v : B.domain, S₀ (B v - ξ • (v : E)) = (v : E))
    (hR : ∀ f : H, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - β • R f = f)
    (hLeftR : ∀ u : A.domain, R (A u - β • (u : H)) = (u : H))
    (hS : ∀ f : E, ∃ h : S f ∈ B.domain, B ⟨S f,h⟩ - β • S f = f)
    (hLeftS : ∀ v : B.domain, S (B v - β • (v : E)) = (v : E))
    (hT : ∀ f : H, ∃ h : T (R₀ f) ∈ B.domain,
      B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(hR₀ f).choose⟩) + D f)
    (hU : ∀ f : E, ∃ h : U (S₀ f) ∈ A.domain,
      A ⟨U (S₀ f),h⟩ = U (B ⟨S₀ f,(hS₀ f).choose⟩) + C f)
    (hOff : ∀ v : B.domain,
      D (U (B v) + C (B v - ξ • (v : E)) - ξ • U (v : E)) = 0)
    (hGlue : ∀ x : E, T (U (χ x)) = χ x) :
    let M := ContinuousLinearMap.id ℂ H + (β-ξ) • R
    let N := ContinuousLinearMap.id ℂ E + (β-ξ) • S
    χ.comp (T.comp (R.comp (U.comp χ))) - χ.comp (S.comp χ) =
      -(χ.comp (S.comp (D.comp (M.comp (C.comp (N.comp χ)))))) := by
  dsimp only
  let δ := β-ξ
  let M := ContinuousLinearMap.id ℂ H + δ • R
  let N := ContinuousLinearMap.id ℂ E + δ • S
  have hF := cutoff_resolvent_commutator_from_reference A B ξ β R₀ R S T D hR₀ hLeftR₀ hR hLeftS hT
  have hB := cutoff_resolvent_commutator_from_reference B A ξ β S₀ S R U C hS₀ hLeftS₀ hS hLeftR hU
  apply ContinuousLinearMap.ext
  intro x
  let f := χ x
  let v : B.domain := ⟨S f,(hS f).choose⟩
  let g := C (N f)
  have hV : B v = f + β • S f := by
    have h := (hS f).choose_spec
    change B v - β • S f = f at h
    exact sub_eq_iff_eq_add.mp h
  have hN : B v - ξ • S f = N f := by
    rw [hV]
    change (f + β • S f) - ξ • S f = f + δ • S f
    dsimp only [δ]
    module
  have hD : D (U f + δ • U (S f) + g) = 0 := by
    have h := hOff v
    change D (U (B v) + C (B v - ξ • S f) - ξ • U (S f)) = 0 at h
    rw [hN,hV,map_add,map_smul] at h
    have hEq : U f + β • U (S f) + C (N f) - ξ • U (S f) =
        U f + δ • U (S f) + g := by
      dsimp only [δ,g]
      module
    rwa [hEq] at h
  have hUf := congrArg (fun L : E →L[ℂ] H => L f) hB
  change U (S f) - R (U f) = R g at hUf
  have hRu : R (U f) = U (S f) - R g := by rw [← hUf]; abel
  have hM : M (U f) + M g = U f + δ • U (S f) + g := by
    change (U f + δ • R (U f)) + (g + δ • R g) = _
    rw [hRu,smul_sub]
    abel
  have hDM : D (M (U f)) = -(D (M g)) := by
    have h := congrArg D hM
    rw [hD,map_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have hTf := congrArg (fun L : H →L[ℂ] E => L (U f)) hF
  change T (R (U f)) - S (T (U f)) = S (D (M (U f))) at hTf
  rw [hGlue x,hDM,map_neg] at hTf
  change χ (T (R (U f))) - χ (S f) = -(χ (S (D (M g))))
  rw [← map_sub,hTf,map_neg]

end WP.V5.Spectral.SchulzeExact
