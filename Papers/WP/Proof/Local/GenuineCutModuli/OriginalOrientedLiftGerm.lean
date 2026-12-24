import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! A common local lift in the positive orientation component determines
the orientation of the actual global quotient lift. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy

variable (Γ Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

/-- Any actual positive local lift fixes the orientation of an ambient
covering lift and determines its true deck equivalence. -/
theorem original_oriented_SL_quotient_lift_of_oriented_germ
    (h : OrbitSurface Γ ≃ₜ OrbitSurface Λ) (A : ℍ ≃ₜ ℍ)
    (hA : IsotopicToIdentity A) (x : ℍ)
    (hx : ∀ᶠ y in 𝓝 x, OrbitSurface.projection Λ (A y) = h (OrbitSurface.projection Γ y)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ), IsotopicToIdentity F ∧
      (∀ᶠ y in 𝓝 x, F y = A y) ∧
      (∀ y, OrbitSurface.projection Λ (F y) = h (OrbitSurface.projection Γ y)) ∧
      ∀ (d : Γ) y, F (d • y) = e d • F y := by
  have hAt : OrbitSurface.projection Λ (A x) = h (OrbitSurface.projection Γ x) :=
    Filter.EventuallyEq.eq_of_nhds hx
  obtain ⟨F,e,hFx,hFπ,hDeck⟩ := original_SL_quotients_homeomorph_lift Γ Λ h x (A x) hAt
  obtain ⟨U,hU,hUx,hInject⟩ :=
    (OrbitSurface.projection_isCoveringMap Λ).isLocalHomeomorph.isLocallyInjective (A x)
  have hAU : ∀ᶠ y in 𝓝 x, A y ∈ U :=
    A.continuous.continuousAt.eventually (hU.mem_nhds hUx)
  have hFU : ∀ᶠ y in 𝓝 x, F y ∈ U :=
    F.continuous.continuousAt.eventually (hU.mem_nhds (hFx.symm ▸ hUx))
  have hEq : ∀ᶠ y in 𝓝 x, F y = A y := by
    filter_upwards [hAU,hFU,hx] with y hyA hyF hy
    exact hInject hyF hyA ((hFπ y).trans hy.symm)
  have hId : ∀ᶠ y in 𝓝 x, (F.trans A.symm) y = y := by
    filter_upwards [hEq] with y hy
    change A.symm (F y) = y
    rw [hy,A.symm_apply_apply]
  have hIso := plane_isotopicToIdentity_composition
    (isotopicToIdentity_of_eventuallyEq (F.trans A.symm) x hId) hA
  have hF : (F.trans A.symm).trans A = F := by
    apply Homeomorph.ext
    intro y
    exact A.apply_symm_apply (F y)
  exact ⟨F,e,hF ▸ hIso,hEq,hFπ,hDeck⟩

end WP.V5.Local.MarkedReference
