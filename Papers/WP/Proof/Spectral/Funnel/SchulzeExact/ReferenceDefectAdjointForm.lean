import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The true forward and reverse differential commutators are linked by
the original closed Laplacian Green form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The original reverse cutoff defect paired against a compact graph test
is minus the original forward differential form applied to that test.
Both graph operations use the given fixed reference defects. -/
theorem reference_cutoff_reverse_defect_adjoint_form
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (ξ : ℂ)
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
    (U D : H →L[ℂ] E) (C : E →L[ℂ] H)
    (hD : ∀ u : A.domain, ∃ h : U (u : H) ∈ B.domain,
      B ⟨U (u : H),h⟩ = U (A u) + D (A u - ξ • (u : H)))
    (hC : ∀ v : B.domain, ∃ h : U.adjoint (v : E) ∈ A.domain,
      A ⟨U.adjoint (v : E),h⟩ = U.adjoint (B v) + C (B v - ξ • (v : E)))
    (u : A.domain) (v : B.domain) :
    inner ℂ (u : H) (C (B v - ξ • (v : E))) =
      -(inner ℂ (D (A u - ξ • (u : H))) (v : E)) := by
  let u' : A.domain := ⟨U.adjoint (v : E),(hC v).choose⟩
  let v' : B.domain := ⟨U (u : H),(hD u).choose⟩
  have hCf : C (B v - ξ • (v : E)) = A u' - U.adjoint (B v) := by
    rw [show A u' = U.adjoint (B v) + C (B v - ξ • (v : E)) from (hC v).choose_spec]
    abel
  have hDf : D (A u - ξ • (u : H)) = B v' - U (A u) := by
    rw [show B v' = U (A u) + D (A u - ξ • (u : H)) from (hD u).choose_spec]
    abel
  rw [hCf,hDf,inner_sub_right,inner_sub_left,neg_sub,← hA u u']
  change inner ℂ (A u) (U.adjoint (v : E)) - inner ℂ (u : H) (U.adjoint (B v)) =
    inner ℂ (U (A u)) (v : E) - inner ℂ (B v') (v : E)
  have hForm : inner ℂ (B v') (v : E) = inner ℂ (U (u : H)) (B v) := hB v' v
  rw [U.adjoint_inner_right (A u) (v : E),U.adjoint_inner_right (u : H) (B v),hForm]

end WP.V5.Spectral.SchulzeExact
