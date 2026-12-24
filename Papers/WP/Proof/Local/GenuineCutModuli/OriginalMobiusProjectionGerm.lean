import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy

/-! A comparison on a common original covering chart may use any actual
orientation-preserving Möbius frame at its target anchor. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable (Γ Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection Λ

/-- The same upstairs open patch, moved by the specified original
Möbius map, gives the exact projection-chart comparison downstairs. -/
theorem original_projection_chart_between_mobius_frames (a : PSL2) (x : ℍ) :
    ∃ E : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Λ),
      π x ∈ E.source ∧
      (∀ᶠ y in 𝓝 x, E (π y) = ρ (a • y)) := by
  let A : ℍ ≃ₜ ℍ := Homeomorph.smul a
  obtain ⟨U,hu,hxu,hπ⟩ :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.isLocallyInjective x
  obtain ⟨V,hv,hxv,hρ⟩ :=
    (OrbitSurface.projection_isCoveringMap Λ).isLocalHomeomorph.isLocallyInjective (A x)
  let W := U ∩ A ⁻¹' V
  have hW : IsOpen W := hu.inter (hv.preimage A.continuous)
  have hA : InjOn (ρ ∘ A) W := fun _ hx _ hy he => A.injective (hρ hx.2 hy.2 he)
  let E₀ := OpenPartialHomeomorph.ofContinuousOpen ((hπ.mono inter_subset_left).toPartialEquiv π W)
    (OrbitSurface.continuous_projection Γ).continuousOn
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap hW
  let E₁ := OpenPartialHomeomorph.ofContinuousOpen (hA.toPartialEquiv (ρ ∘ A) W)
    ((OrbitSurface.continuous_projection Λ).comp A.continuous).continuousOn
    ((OrbitSurface.isOpenQuotientMap_projection Λ).isOpenMap.comp A.isOpenMap) hW
  let E := E₀.symm.trans E₁
  have hAll (y : ℍ) (hy : y ∈ W) : π y ∈ E.source ∧ E (π y) = ρ (A y) := by
    have hInv : E₀.symm (π y) = y := E₀.left_inv (show y ∈ E₀.source from hy)
    have hy' : E₀.symm (π y) ∈ E₁.source := by rw [hInv]; exact hy
    refine ⟨⟨E₀.map_source hy,hy'⟩,?_⟩
    change ρ (A (E₀.symm (π y))) = ρ (A y)
    rw [hInv]
  exact ⟨E,(hAll x ⟨hxu,hxv⟩).1,
    Filter.mem_of_superset (hW.mem_nhds ⟨hxu,hxv⟩) (fun y hy => (hAll y hy).2)⟩

theorem plane_isotopicToIdentity_composition {H J : ℍ ≃ₜ ℍ}
    (hH : IsotopicToIdentity H) (hJ : IsotopicToIdentity J) : IsotopicToIdentity (H.trans J) := by
  obtain ⟨F,hF0,hF1,hF,hFinv⟩ := hH
  obtain ⟨G,hG0,hG1,hG,hGinv⟩ := hJ
  refine ⟨fun t => (F t).trans (G t),?_,?_,?_,?_⟩
  · exact congrArg₂ Homeomorph.trans hF0 hG0
  · exact congrArg₂ Homeomorph.trans hF1 hG1
  · exact hG.comp (continuous_fst.prodMk hF)
  · exact hFinv.comp (continuous_fst.prodMk hGinv)

/-- Inversion retains the same jointly continuous orientation choice. -/
theorem plane_isotopicToIdentity_symm {H : ℍ ≃ₜ ℍ} (hH : IsotopicToIdentity H) :
    IsotopicToIdentity H.symm := by
  obtain ⟨F,hF0,hF1,hF,hFinv⟩ := hH
  refine ⟨fun t => (F t).symm,?_,?_,hFinv,?_⟩
  · exact congrArg Homeomorph.symm hF0
  · exact congrArg Homeomorph.symm hF1
  · simpa only [Homeomorph.symm_symm] using hF

/-- A common actual Möbius germ normalizes the plane lift to the
orientation-preserving component and preserves the two literal decks. -/
theorem original_oriented_SL_quotient_lift_of_mobius_germ
    (h : OrbitSurface Γ ≃ₜ OrbitSurface Λ) (a : PSL2) (x : ℍ)
    (hx : ∀ᶠ y in 𝓝 x, ρ (a • y) = h (π y)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ),
      IsotopicToIdentity F ∧ (∀ᶠ y in 𝓝 x, F y = a • y) ∧
      (∀ z, ρ (F z) = h (π z)) ∧ (∀ (b : Γ) z, F (b • z) = e b • F z) := by
  let A : ℍ ≃ₜ ℍ := Homeomorph.smul a
  have hAt : ρ (A x) = h (π x) := Filter.EventuallyEq.eq_of_nhds hx
  obtain ⟨F,e,hFx,hFπ,hDeck⟩ := original_SL_quotients_homeomorph_lift Γ Λ h x (A x) hAt
  obtain ⟨U,hU,hUx,hInject⟩ :=
    (OrbitSurface.projection_isCoveringMap Λ).isLocalHomeomorph.isLocallyInjective (A x)
  have hAU : ∀ᶠ y in 𝓝 x, A y ∈ U :=
    A.continuous.continuousAt.eventually (hU.mem_nhds hUx)
  have hFU : ∀ᶠ y in 𝓝 x, F y ∈ U :=
    F.continuous.continuousAt.eventually (hFx.symm ▸ hU.mem_nhds hUx)
  have hEq : ∀ᶠ y in 𝓝 x, F y = A y := by
    filter_upwards [hAU,hFU,hx] with y hAy hFy hyp
    exact hInject hFy hAy ((hFπ y).trans hyp.symm)
  have hId : ∀ᶠ y in 𝓝 x, (F.trans A.symm) y = y := by
    filter_upwards [hEq] with y hy
    change A.symm (F y) = y
    rw [hy,A.symm_apply_apply]
  have hIso₀ := isotopicToIdentity_of_eventuallyEq (F.trans A.symm) x hId
  have hIso₁ : IsotopicToIdentity A := psl_smul_isotopicToIdentity a
  have hComp := plane_isotopicToIdentity_composition hIso₀ hIso₁
  have hF' : (F.trans A.symm).trans A = F := by
    apply Homeomorph.ext
    intro y
    exact A.apply_symm_apply (F y)
  rw [hF'] at hComp
  exact ⟨F,e,hComp,hEq,hFπ,hDeck⟩

end WP.V5.Local.MarkedReference
