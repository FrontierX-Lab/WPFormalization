import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel

/-! Nested original cutoff identities put a separated model Green row
on both sides of the exterior relative resolvent. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The two exact original cutoff identities give a relative resolvent
sandwich with a separated end inverse on both sides. The extra part of
the graph commutator vanishes on the exterior support. -/
theorem two_cutoff_relative_resolvent_sandwich
    (R : H →L[ℂ] H) (S χ : E →L[ℂ] E) (T U : H →L[ℂ] E)
    (D D₀ : H →L[ℂ] E) (C : E →L[ℂ] H)
    (hT : T.comp R - S.comp T = S.comp (D.comp R + D₀))
    (hU : R.comp (U.adjoint.comp χ) = U.adjoint.comp (S.comp χ) + R.comp (C.comp (S.comp χ)))
    (hGlue : T.comp (U.adjoint.comp χ) = χ)
    (hOff : D₀.comp (U.adjoint.comp χ) = 0) :
    χ.comp (T.comp (R.comp (U.adjoint.comp χ))) - χ.comp (S.comp χ) =
      (χ.comp S).comp ((D.comp U.adjoint + D.comp (R.comp C)).comp (S.comp χ)) := by
  apply ContinuousLinearMap.ext
  intro x
  have h1 := congrArg (fun V : H →L[ℂ] E => V (U.adjoint (χ x))) hT
  have h2 := congrArg (fun V : E →L[ℂ] H => V x) hU
  have h3 := congrArg (fun V : E →L[ℂ] E => V x) hGlue
  have h4 := congrArg (fun V : E →L[ℂ] E => V x) hOff
  change T (R (U.adjoint (χ x))) - S (T (U.adjoint (χ x))) =
    S (D (R (U.adjoint (χ x))) + D₀ (U.adjoint (χ x))) at h1
  change R (U.adjoint (χ x)) = U.adjoint (S (χ x)) + R (C (S (χ x))) at h2
  change T (U.adjoint (χ x)) = χ x at h3
  change D₀ (U.adjoint (χ x)) = 0 at h4
  have hD := congrArg D h2
  rw [map_add] at hD
  rw [h3,h4,add_zero,hD] at h1
  change χ (T (R (U.adjoint (χ x)))) - χ (S (χ x)) =
    χ (S (D (U.adjoint (S (χ x))) + D (R (C (S (χ x))))))
  rw [← map_sub,h1]

end WP.V5.Spectral.SchulzeExact
