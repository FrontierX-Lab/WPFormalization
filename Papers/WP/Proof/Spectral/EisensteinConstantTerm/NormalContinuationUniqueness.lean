import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Mathlib.Analysis.Meromorphic.Order

/-! Normal-form scalar continuation is fixed by the original left-coset
series. This permits replacing the original family by any genuine spectral
construction only after matching that same initial series. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- Normal meromorphic representatives that agree near one point agree on
the same preconnected domain, including their prescribed isolated values. -/
theorem meromorphicNFOn_eqOn_of_eventuallyEq
    {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hU : IsPreconnected U) {s : ℂ} (hs : s ∈ U) (h : f =ᶠ[𝓝 s] g) : EqOn f g U := by
  have hD : MeromorphicOn (f-g) U := hf.meromorphicOn.sub hg.meromorphicOn
  have h₀ : f-g =ᶠ[𝓝[≠] s] 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with x hx
    exact sub_eq_zero.mpr hx
  have ht : meromorphicOrderAt (f-g) s = ⊤ := meromorphicOrderAt_eq_top_iff.mpr h₀
  intro z hz
  have htz : meromorphicOrderAt (f-g) z = ⊤ :=
    hD.meromorphicOrderAt_eq_top_of_isPreconnected hU hs hz ht
  have hp : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htz] with x hx
    exact sub_eq_zero.mp hx
  exact ((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz)).mp hp |>.eq_of_nhds

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Two original Eisenstein identifications agree on the exact entire
spectral parameter, including the prescribed isolated values. -/
theorem original_eisenstein_normal_identification_unique
    {E F : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) (hF : EisensteinIdentification Γ C F) : E = F := by
  funext j s x
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
  have hInit : (fun t => E j t (OrbitSurface.projection Γ z)) =ᶠ[𝓝 (2 : ℂ)]
      (fun t => F j t (OrbitSurface.projection Γ z)) := by
    have hHalf : ∀ᶠ t : ℂ in 𝓝 (2 : ℂ), 1 < t.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hHalf] with t ht
    exact (hE.1 j t ht z).2.trans (hF.1 j t ht z).2.symm
  exact meromorphicNFOn_eqOn_of_eventuallyEq
    (hE.2.1 j (OrbitSurface.projection Γ z)) (hF.2.1 j (OrbitSurface.projection Γ z))
    isPreconnected_univ (mem_univ (2 : ℂ)) hInit (mem_univ s)

#print axioms meromorphicNFOn_eqOn_of_eventuallyEq
#print axioms original_eisenstein_normal_identification_unique

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
