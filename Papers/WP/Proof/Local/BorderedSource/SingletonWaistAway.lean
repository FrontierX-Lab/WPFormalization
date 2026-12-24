import Papers.WP.Proof.Local.BorderedSource.SingletonWaistComponents
import Papers.WP.Proof.Local.BorderedSource.RelativeWaistComponent

/-! On a separating simple waist the complement of the inherited root
component is the one actual opposite component of the full quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CutTree
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)

private theorem in_component_iff_label {X : Type*} [TopologicalSpace X]
    (U : Set X) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    y ∈ connectedComponentIn U x ↔
      ConnectedComponents.mk (⟨y,hy⟩ : U) = ConnectedComponents.mk ⟨x,hx⟩ := by
  rw [connectedComponentIn_eq_image hx]
  change (↑(⟨y,hy⟩ : U) : X) ∈ Subtype.val '' connectedComponent (⟨x,hx⟩ : U) ↔ _
  rw [Subtype.val_injective.mem_set_image, ConnectedComponents.coe_eq_coe']

/-- Once a point exists off the root side, that side's entire complement
away from the original waist is its single actual connected component. -/
theorem singleton_waist_away_eq_component (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period))
    (x y : ℍ)
    (hx : projection Γ x ∉ projection Γ '' axisSet (a.deck : PSL2))
    (hy : projection Γ y ∉ projection Γ '' axisSet (a.deck : PSL2))
    (hOther : projection Γ y ∉ waistOpenSide Γ (a.deck : PSL2) x) :
    (projection Γ '' axisSet (a.deck : PSL2))ᶜ \ waistOpenSide Γ (a.deck : PSL2) x =
      waistOpenSide Γ (a.deck : PSL2) y := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let U := (projection Γ '' axisSet (a.deck : PSL2))ᶜ
  have hU : (downstairsCut Γ cut)ᶜ = U := by
    unfold downstairsCut U
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    simp only [cut,pslAxisTrace,iUnion_const]
  have hAtMostTwo : ∃ c d : ConnectedComponents U, ∀ z, z = c ∨ z = d := by
    have h := singleton_waist_downstairs_cases Γ a hSimple
    change ∃ c d : ConnectedComponents ↥((downstairsCut Γ cut)ᶜ), ∀ z, z = c ∨ z = d at h
    rwa [hU] at h
  let X₀ := ConnectedComponents.mk (⟨projection Γ x,hx⟩ : U)
  let X₁ := ConnectedComponents.mk (⟨projection Γ y,hy⟩ : U)
  have hNe : X₁ ≠ X₀ := fun h =>
    hOther ((in_component_iff_label U hx hy).mpr h)
  obtain ⟨c,d,hCases⟩ := hAtMostTwo
  have hAll (z : ConnectedComponents U) : z = X₀ ∨ z = X₁ := by
    rcases hCases X₀ with he | he
    · have hz := (hCases X₁).resolve_left (fun h => hNe (h.trans he.symm))
      simpa only [←he,←hz] using hCases z
    · have hz := (hCases X₁).resolve_right (fun h => hNe (h.trans he.symm))
      simpa only [←he,←hz,or_comm] using hCases z
  change U \ connectedComponentIn U (projection Γ x) = connectedComponentIn U (projection Γ y)
  ext z
  constructor
  · rintro ⟨hz,hNot⟩
    have hZ := (hAll (ConnectedComponents.mk (⟨z,hz⟩ : U))).resolve_left
      (fun h => hNot ((in_component_iff_label U hx hz).mpr h))
    exact (in_component_iff_label U hy hz).mpr hZ
  · intro hz
    have hMem := connectedComponentIn_subset U (projection Γ y) hz
    refine ⟨hMem,fun h => hNe ?_⟩
    exact ((in_component_iff_label U hy hMem).mp hz).symm.trans
      ((in_component_iff_label U hx hMem).mp h)

end WP.V5.Local.BorderedSource
