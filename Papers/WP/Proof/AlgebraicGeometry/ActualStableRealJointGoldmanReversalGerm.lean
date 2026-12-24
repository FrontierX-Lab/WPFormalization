import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedRegluingAlongDescriptor

/-! Lifting a prescribed antiholomorphic germ to an equivariant plane reversal. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

variable (Γ Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection Λ

theorem mirror_chart_between (a : PSL2) (x : ℍ) :
    ∃ E : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Λ),
      π x ∈ E.source ∧
      (∀ᶠ y in 𝓝 x, E (π y) = ρ (vertical (a • y))) := by
  let A : ℍ ≃ₜ ℍ := (Homeomorph.smul a).trans vertical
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

theorem mirror_lift_of_germ
    (h : OrbitSurface Γ ≃ₜ OrbitSurface Λ) (a : PSL2) (x : ℍ)
    (hx : ∀ᶠ y in 𝓝 x, ρ (vertical (a • y)) = h (π y)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ),
      IsotopicToIdentity (F.trans vertical) ∧ (∀ᶠ y in 𝓝 x, F y = vertical (a • y)) ∧
      (∀ z, ρ (F z) = h (π z)) ∧ (∀ (b : Γ) z, F (b • z) = e b • F z) := by
  let A : ℍ ≃ₜ ℍ := (Homeomorph.smul a).trans vertical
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
  let B : ℍ ≃ₜ ℍ := Homeomorph.smul a
  have hId : ∀ᶠ y in 𝓝 x, ((F.trans vertical).trans B.symm) y = y := by
    filter_upwards [hEq] with y hy
    change B.symm (vertical (F y)) = y
    rw [hy, show A y = vertical (B y) from rfl, vertical_twice, B.symm_apply_apply]
  have hIso := isotopicToIdentity_of_eventuallyEq _ x hId
  have hComp := plane_isotopicToIdentity_composition hIso (psl_smul_isotopicToIdentity a)
  have hF : ((F.trans vertical).trans B.symm).trans B = F.trans vertical := by
    apply Homeomorph.ext
    intro y
    exact B.apply_symm_apply _
  exact ⟨F,e,hF ▸ hComp,hEq,hFπ,hDeck⟩

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
