import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventIdentities
import Mathlib.Tactic.Module

/-! A bounded cutoff commutator at the fixed original negative inverse
controls the exact cutoff identity at every common resolvent parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The graph cutoff commutator needs only its bounded composition with
one reference inverse. The original graph identities then give its exact
value at any parameter where both original inverses are defined. -/
theorem cutoff_resolvent_commutator_from_reference
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (ξ β : ℂ)
    (R₀ R : H →L[ℂ] H) (S : K →L[ℂ] K) (T D : H →L[ℂ] K)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (hL₀ : ∀ u : A.domain, R₀ (A u - ξ • (u : H)) = (u : H))
    (hR : ∀ f : H, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - β • R f = f)
    (hS : ∀ v : B.domain, S (B v - β • (v : K)) = (v : K))
    (hT : ∀ f : H, ∃ h : T (R₀ f) ∈ B.domain,
      B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(hR₀ f).choose⟩) + D f) :
    T.comp R - S.comp T = S.comp (D.comp (ContinuousLinearMap.id ℂ H + (β-ξ) • R)) := by
  apply ContinuousLinearMap.ext
  intro f
  let u : A.domain := ⟨R f,(hR f).choose⟩
  have hf : A u - β • R f = f := (hR f).choose_spec
  let j := f + (β-ξ) • R f
  have hj : A u - ξ • R f = j := by
    calc
      _ = (A u - β • R f) + (β-ξ) • R f := by module
      _ = _ := congrArg (fun x => x + (β-ξ) • R f) hf
  have hEq : R₀ j = R f := by
    rw [← hj]
    exact hL₀ u
  let u₀ : A.domain := ⟨R₀ j,(hR₀ j).choose⟩
  have hu : u₀ = u := Subtype.ext hEq
  obtain ⟨hDomain,hGraph⟩ := hT j
  let v : B.domain := ⟨T (R₀ j),hDomain⟩
  have hv : (v : K) = T (R f) := congrArg T hEq
  have hG : B v = T (A u₀) + D j := hGraph
  have hTf : T f = T (A u) - β • T (R f) := by
    calc
      _ = T (A u - β • R f) := congrArg T hf.symm
      _ = _ := by rw [map_sub,map_smul]
  have he : B v - β • (v : K) = T f + D j := by
    rw [hG,hu,hv,hTf]
    abel
  have hSolution := (hS v)
  rw [he,map_add,hv] at hSolution
  change T (R f) - S (T f) = S (D j)
  rw [← hSolution]
  abel

end WP.V5.Spectral.SchulzeExact
