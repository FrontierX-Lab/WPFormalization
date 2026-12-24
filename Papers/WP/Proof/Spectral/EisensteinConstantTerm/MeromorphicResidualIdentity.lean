import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

/-! The two uses of the meromorphic identity principle in the finite
residual system are valid also for normed-space-valued residuals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- A genuine meromorphic residual vanishing on an open spectral region
vanishes on a punctured neighbourhood of each parameter. -/
theorem meromorphic_residual_eventually_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (f : ℂ → V)
    (hf : Meromorphic f) (s₀ : ℂ) (h₀ : f =ᶠ[𝓝 s₀] 0) (s : ℂ) :
    f =ᶠ[𝓝[≠] s] 0 := by
  have hTop : meromorphicOrderAt f s₀ = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
    (h₀.filter_mono nhdsWithin_le_nhds)
  have hM : MeromorphicOn f univ := fun z _ => hf z
  exact meromorphicOrderAt_eq_top_iff.mp
    (hM.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ s₀) (mem_univ s) hTop)

/-- One regular, nonzero value ensures that a meromorphic determinant is
nonzero on a punctured neighbourhood of every parameter. -/
theorem meromorphic_residual_det_eventually_ne_zero
    (d : ℂ → ℂ) (hd : Meromorphic d) (s₀ : ℂ)
    (hA : ContinuousAt d s₀) (h₀ : d s₀≠0) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, d z≠0 := by
  rcases (hd s).eventually_eq_zero_or_eventually_ne_zero with hs|hs
  · exfalso
    have hM : MeromorphicOn d univ := fun z _ => hd z
    have hTop : meromorphicOrderAt d s=⊤ := meromorphicOrderAt_eq_top_iff.mpr hs
    have hZero : d =ᶠ[𝓝[≠] s₀] 0 := meromorphicOrderAt_eq_top_iff.mp
      (hM.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ s₀) hTop)
    have hLim₀ : Tendsto d (𝓝[≠] s₀) (𝓝 (0:ℂ)) :=
      tendsto_const_nhds.congr' hZero.symm
    exact h₀ (tendsto_nhds_unique hA.continuousWithinAt hLim₀)
  · exact hs

#print axioms meromorphic_residual_eventually_zero
#print axioms meromorphic_residual_det_eventually_ne_zero

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
